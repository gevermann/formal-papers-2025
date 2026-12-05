module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.GraphCoding
public import Papers.arxiv_2512_09832.CotreeBiInterpretation

/-!
# Cycle-Free Graph Reduction: Geometry, Girth, and Rigid Marker Witnesses

This module builds the geometric and combinatorial core of the Section 4 CBF-reduction
`AllGraphs → FreeClass G` whenever a finite graph `G` contains an induced cycle `C_k` (`k ≥ 3`).

For a parameter `n ≥ 4`, given a graph `H` on `ℕ`, we construct a simple graph
`cfGraphConfig n hn H` on `ℕ` using a fixed, `H`-independent vertex layout:
- Designated vertices `dom v` at `3 * v`, each carrying a rigid marker `R_n` at
  `3 * (v * n + i) + 1` (`0 ≤ i < n`).
- For each unordered pair `p` representing `{pairU p < pairV p}`, a fixed-size gadget
  `pairGad p j` at `3 * (p * (5 * n + 6) + j) + 2` (`0 ≤ j < 5 * n + 6`) consisting of a path
  `P_{n+2}` (`dom u - p_0 - ... - p_{n-1} - dom v`) with symmetric `R_{n+1}` / `R_{n+2}` markers
  attached at `(p_0, p_{n-1})` vs `(p_1, p_{n-2})` encoding whether `H.Adj u v`.

Because the layout is fixed-size and path-reversal symmetric, every permutation `f : Equiv.Perm ℕ`
lifts to a group homomorphism `mapCFPerm n hn f : Equiv.Perm ℕ` independent of the edge relation.
We prove:
- Every simple cycle of length `≤ n + 2` in `cfGraphConfig n hn H` lies inside a single marker `R_m`
  (`m ∈ {n, n + 1, n + 2}`), so `cfGraphConfig n hn H` contains no cycle of length `< n` (hence lies
  in `FreeClass G` when `C_{n-1} ↪g G`).
- Designated vertices are exactly those with `≥ 5` distinct neighbors, and non-designated vertices
  are characterized by a disjoint existential condition `isNonDesig`.
- Every connecting path `P_{n+2}` and every attached marker `R_m` (`m ∈ {n, n + 1, n + 2}`) is
  uniquely determined by existential witnesses `IsPathWitness` and `IsMarkerWitness`.
-/

public section

namespace Papers.arxiv_2512_09832

open FirstOrder SimpleGraph TauCeti TauCeti.RelationalConfiguration

section CycleFreeGeometry

/-! ### 1. Unordered pair encoding `{(u, v) | u < v} ≃ ℕ` -/

/-- Smaller endpoint of the `p`-th unordered pair `{u < v}`. -/
@[expose] def pairU (p : ℕ) : ℕ := p.unpair.1
/-- Larger endpoint of the `p`-th unordered pair `{u < v}`. -/
@[expose] def pairV (p : ℕ) : ℕ := p.unpair.1 + p.unpair.2 + 1
/-- Index of the unordered pair `{u, v}` (`u ≠ v`). -/
@[expose] def pairIdx (u v : ℕ) : ℕ := Nat.pair (min u v) (max u v - min u v - 1)
theorem pairU_lt_pairV (p : ℕ) : pairU p < pairV p := by dsimp only [pairU, pairV]; omega
theorem pairU_pairIdx {u v : ℕ} (_ : u ≠ v) : pairU (pairIdx u v) = min u v := by
  simp [pairU, pairIdx]
theorem pairV_pairIdx {u v : ℕ} (h : u ≠ v) : pairV (pairIdx u v) = max u v := by
  dsimp only [pairV, pairIdx]; rw [Nat.unpair_pair]
  have : min u v < max u v := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hgt
  omega
theorem pairIdx_comm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  simp [pairIdx, min_comm, max_comm]
theorem pairIdx_pairU_pairV (p : ℕ) : pairIdx (pairU p) (pairV p) = p := by
  have hlt : pairU p < pairV p := pairU_lt_pairV p
  dsimp only [pairIdx]; rw [min_eq_left hlt.le, max_eq_right hlt.le]; dsimp only [pairU, pairV]
  have : p.unpair.1 + p.unpair.2 + 1 - p.unpair.1 - 1 = p.unpair.2 := by omega
  rw [this, Nat.pair_unpair]
theorem primrec_pairU : Primrec pairU := primrec_unpairL
theorem primrec_pairV : Primrec pairV :=
  Primrec.succ.comp (Primrec.nat_add.comp primrec_unpairL primrec_unpairR)
theorem primrec_pairIdx : Primrec (fun p : ℕ × ℕ => pairIdx p.1 p.2) :=
  (Primrec.encode.of_eq fun _ => rfl).comp (Primrec.pair
    (Primrec.nat_min.comp Primrec.fst Primrec.snd)
    (Primrec.nat_sub.comp
      (Primrec.nat_sub.comp (Primrec.nat_max.comp Primrec.fst Primrec.snd)
        (Primrec.nat_min.comp Primrec.fst Primrec.snd))
      (.const 1)))

/-! ### 2. Fixed-size vertex layout `CFVertex n ≃ ℕ` -/

/-- Number of gadget vertices per unordered pair `{u, v}`. -/
@[expose] def cfPairSize (n : ℕ) : ℕ := 5 * n + 6

/-- Structured vertex type of the cycle-free reduction graph with parameter `n ≥ 4`. -/
inductive CFVertex (n : ℕ) : Type
  | dom (v : ℕ) : CFVertex n
  | domMark (v : ℕ) (i : Fin n) : CFVertex n
  | pairGad (p : ℕ) (j : Fin (cfPairSize n)) : CFVertex n
  deriving DecidableEq

/-- Arithmetic bijection `CFVertex n ≃ ℕ`. -/
@[expose] def cfVertexEquiv (n : ℕ) (hn : 4 ≤ n) : CFVertex n ≃ ℕ where
  toFun
    | .dom v => 3 * v
    | .domMark v i => 3 * (v * n + i.1) + 1
    | .pairGad p j => 3 * (p * cfPairSize n + j.1) + 2
  invFun u :=
    if u % 3 = 0 then .dom (u / 3)
    else if u % 3 = 1 then
      let q := u / 3
      .domMark (q / n) ⟨q % n, Nat.mod_lt _ (by omega)⟩
    else
      let q := u / 3
      .pairGad (q / cfPairSize n) ⟨q % cfPairSize n, Nat.mod_lt _ (by dsimp [cfPairSize]; omega)⟩
  left_inv x := by
    cases x with
    | dom v => simp
    | domMark v i =>
      have hi := i.2
      have hq1 : (v * n + i.1) / n = v := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
      have hq2 : (v * n + i.1) % n = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      simp [show (3 * (v * n + i.1) + 1) % 3 = 1 by omega,
        show (3 * (v * n + i.1) + 1) / 3 = v * n + i.1 by omega, hq1, hq2]
    | pairGad p j =>
      have hj := j.2; have hpos : 0 < cfPairSize n := by dsimp [cfPairSize]; omega
      have hq1 : (p * cfPairSize n + j.1) / cfPairSize n = p := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
      have hq2 : (p * cfPairSize n + j.1) % cfPairSize n = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      simp [show (3 * (p * cfPairSize n + j.1) + 2) % 3 = 2 by omega,
        show (3 * (p * cfPairSize n + j.1) + 2) / 3 = p * cfPairSize n + j.1 by omega, hq1, hq2]
  right_inv u := by
    by_cases h0 : u % 3 = 0
    · simp only [h0, ↓reduceIte]; omega
    · by_cases h1 : u % 3 = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
        have hdm := Nat.div_add_mod (u / 3) n
        rw [Nat.mul_comm] at hdm; omega
      · simp only [h0, h1, ↓reduceIte]
        have hdm := Nat.div_add_mod (u / 3) (cfPairSize n)
        rw [Nat.mul_comm] at hdm; omega

theorem cfVertexEquiv_dom (n : ℕ) (hn : 4 ≤ n) (v : ℕ) :
    cfVertexEquiv n hn (.dom v) = 3 * v := rfl

theorem cfVertexEquiv_symm_mul3 (n : ℕ) (hn : 4 ≤ n) (v : ℕ) :
    (cfVertexEquiv n hn).symm (3 * v) = .dom v :=
  (cfVertexEquiv n hn).symm_apply_apply (.dom v)

/-! ### 3. Local marker `R_m` and symmetric pair gadget `P_{n+2}` -/

/-- Attachment endpoints inside the `m` non-attachment vertices `0, ..., m - 1` of `R_m`:
`0` (`s_m`, carrying the leaf `m - 1`) and `m - 2`. -/
@[expose] def rmAttach (m i : ℕ) : Bool :=
  decide (i = 0) || decide (i = m - 2)

/-- Directed internal edges among non-attachment vertices `0, ..., m - 1` of `R_m`:
path `0 - 1 - ... - (m - 2)` plus leaf `0 - (m - 1)`. -/
@[expose] def rmLocalAdjDir (m i j : ℕ) : Bool :=
  (decide (i + 1 < m - 1) && decide (j = i + 1)) ||
  (decide (i = 0) && decide (j = m - 1))

/-- Symmetric internal adjacency on the `m` non-attachment vertices `0, ..., m - 1` of `R_m`. -/
@[expose] def rmLocalAdj (m i j : ℕ) : Bool :=
  rmLocalAdjDir m i j || rmLocalAdjDir m j i

theorem rmLocalAdj_symm (m i j : ℕ) : rmLocalAdj m i j = rmLocalAdj m j i := by
  simp [rmLocalAdj, Bool.or_comm]

theorem rmLocalAdj_irrefl (m : ℕ) (hm : 4 ≤ m) (i : ℕ) : rmLocalAdj m i i = false := by
  simp only [rmLocalAdj, rmLocalAdjDir, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor <;> constructor <;> omega

/-- Path-reversal involution on `Fin (cfPairSize n)` swapping `p_i ↔ p_{n-1-i}`,
`R_{n+1} #0 ↔ R_{n+1} #1`, and `R_{n+2} #0 ↔ R_{n+2} #1`. -/
@[expose] def flipLocalNat (n j : ℕ) : ℕ :=
  if j < n then n - 1 - j
  else if j < 2 * n + 1 then j + (n + 1)
  else if j < 3 * n + 2 then j - (n + 1)
  else if j < 4 * n + 4 then j + (n + 2)
  else j - (n + 2)

theorem flipLocalNat_lt (n j : ℕ) (hj : j < cfPairSize n) :
    flipLocalNat n j < cfPairSize n := by
  dsimp only [flipLocalNat, cfPairSize] at hj ⊢; split_ifs <;> omega

theorem flipLocalNat_involutive (n j : ℕ) (hj : j < cfPairSize n) :
    flipLocalNat n (flipLocalNat n j) = j := by
  dsimp only [flipLocalNat, cfPairSize] at hj ⊢; split_ifs <;> omega

/-- `Fin`-level path-reversal involution. -/
@[expose] def flipLocal (n : ℕ) (j : Fin (cfPairSize n)) : Fin (cfPairSize n) :=
  ⟨flipLocalNat n j.1, flipLocalNat_lt n j.1 j.2⟩

theorem flipLocal_involutive (n : ℕ) (j : Fin (cfPairSize n)) :
    flipLocal n (flipLocal n j) = j :=
  Fin.ext (flipLocalNat_involutive n j.1 j.2)

/-- Internal directed edges of a pair gadget on `[0, 5 * n + 6)`:
- path `0 - 1 - ... - (n - 1)`,
- `R_{n+1} #0` at `[n, 2n+1)` attached to `if adj then 0 else 1`,
- `R_{n+1} #1` at `[2n+1, 3n+2)` attached to `if adj then n-1 else n-2`,
- `R_{n+2} #0` at `[3n+2, 4n+4)` attached to `if adj then 1 else 0`,
- `R_{n+2} #1` at `[4n+4, 5n+6)` attached to `if adj then n-2 else n-1`. -/
@[expose] def pairLocalAdjDir (n : ℕ) (adj : Bool) (i j : ℕ) : Bool :=
  (decide (i + 1 < n) && decide (j = i + 1)) ||
  -- R_{n+1} #0 at [n, 2n+1)
  (decide (i = if adj then 0 else 1) && decide (n ≤ j) && decide (j < 2 * n + 1) &&
    rmAttach (n + 1) (j - n)) ||
  (decide (n ≤ i) && decide (i < 2 * n + 1) && decide (n ≤ j) && decide (j < 2 * n + 1) &&
    rmLocalAdjDir (n + 1) (i - n) (j - n)) ||
  -- R_{n+1} #1 at [2n+1, 3n+2)
  (decide (i = if adj then n - 1 else n - 2) && decide (2 * n + 1 ≤ j) &&
    decide (j < 3 * n + 2) && rmAttach (n + 1) (j - (2 * n + 1))) ||
  (decide (2 * n + 1 ≤ i) && decide (i < 3 * n + 2) && decide (2 * n + 1 ≤ j) &&
    decide (j < 3 * n + 2) && rmLocalAdjDir (n + 1) (i - (2 * n + 1)) (j - (2 * n + 1))) ||
  -- R_{n+2} #0 at [3n+2, 4n+4)
  (decide (i = if adj then 1 else 0) && decide (3 * n + 2 ≤ j) && decide (j < 4 * n + 4) &&
    rmAttach (n + 2) (j - (3 * n + 2))) ||
  (decide (3 * n + 2 ≤ i) && decide (i < 4 * n + 4) && decide (3 * n + 2 ≤ j) &&
    decide (j < 4 * n + 4) && rmLocalAdjDir (n + 2) (i - (3 * n + 2)) (j - (3 * n + 2))) ||
  -- R_{n+2} #1 at [4n+4, 5n+6)
  (decide (i = if adj then n - 2 else n - 1) && decide (4 * n + 4 ≤ j) &&
    decide (j < 5 * n + 6) && rmAttach (n + 2) (j - (4 * n + 4))) ||
  (decide (4 * n + 4 ≤ i) && decide (i < 5 * n + 6) && decide (4 * n + 4 ≤ j) &&
    decide (j < 5 * n + 6) && rmLocalAdjDir (n + 2) (i - (4 * n + 4)) (j - (4 * n + 4)))

/-- Symmetric local adjacency on a pair gadget `[0, 5 * n + 6)`. -/
@[expose] def pairLocalAdj (n : ℕ) (adj : Bool) (i j : ℕ) : Bool :=
  pairLocalAdjDir n adj i j || pairLocalAdjDir n adj j i

theorem pairLocalAdj_symm (n : ℕ) (adj : Bool) (i j : ℕ) :
    pairLocalAdj n adj i j = pairLocalAdj n adj j i := by simp [pairLocalAdj, Bool.or_comm]
theorem flipLocalNat_of_lt_n {n j : ℕ} (hj : j < n) : flipLocalNat n j = n - 1 - j := by
  simp [flipLocalNat, hj]
theorem flipLocalNat_of_m1 {n j : ℕ} (h1 : n ≤ j) (h2 : j < 2 * n + 1) :
    flipLocalNat n j = j + (n + 1) := by simp [flipLocalNat, show ¬ j < n by omega, h2]
theorem flipLocalNat_of_m2 {n j : ℕ} (h1 : 2 * n + 1 ≤ j) (h2 : j < 3 * n + 2) :
    flipLocalNat n j = j - (n + 1) := by
  simp [flipLocalNat, show ¬ j < n by omega, show ¬ j < 2 * n + 1 by omega, h2]
theorem flipLocalNat_of_m3 {n j : ℕ} (h1 : 3 * n + 2 ≤ j) (h2 : j < 4 * n + 4) :
    flipLocalNat n j = j + (n + 2) := by
  simp [flipLocalNat, show ¬ j < n by omega, show ¬ j < 2 * n + 1 by omega,
    show ¬ j < 3 * n + 2 by omega, h2]
theorem flipLocalNat_of_m4 {n j : ℕ} (h1 : 4 * n + 4 ≤ j) :
    flipLocalNat n j = j - (n + 2) := by
  simp [flipLocalNat, show ¬ j < n by omega, show ¬ j < 2 * n + 1 by omega,
    show ¬ j < 3 * n + 2 by omega, show ¬ j < 4 * n + 4 by omega]

theorem pairLocalAdj_irrefl (n : ℕ) (hn : 4 ≤ n) (adj : Bool) (i : ℕ) :
    pairLocalAdj n adj i i = false := by
  have h1 : pairLocalAdjDir n adj i i = false := by
    cases adj <;>
    simp only [pairLocalAdjDir, rmAttach, rmLocalAdjDir, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, ↓reduceIte, Bool.false_eq_true] <;> omega
  simp [pairLocalAdj, h1]

theorem pairLocalAdj_flipLocalNat (n : ℕ) (hn : 4 ≤ n) (adj : Bool) {i j : ℕ}
    (hi : i < cfPairSize n) (hj : j < cfPairSize n) :
    pairLocalAdj n adj (flipLocalNat n i) (flipLocalNat n j) = pairLocalAdj n adj i j := by
  have hdir : ∀ a b, a < cfPairSize n → b < cfPairSize n → pairLocalAdjDir n adj a b = true →
      pairLocalAdj n adj (flipLocalNat n a) (flipLocalNat n b) = true := by
    intro a b ha hb h; dsimp only [cfPairSize] at ha hb
    cases adj <;>
    · simp only [pairLocalAdjDir, rmAttach, rmLocalAdjDir, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] at h
      simp only [pairLocalAdj, pairLocalAdjDir, rmAttach, rmLocalAdjDir, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
      rcases h with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
      · rw [flipLocalNat_of_lt_n (by omega), flipLocalNat_of_lt_n (by omega)]
        right; left; left; left; left; left; left; left; left; omega
      · rw [flipLocalNat_of_lt_n (by omega), flipLocalNat_of_m1 (by omega) (by omega)]
        left; left; left; left; left; left; right; omega
      · rw [flipLocalNat_of_m1 (by omega) (by omega), flipLocalNat_of_m1 (by omega) (by omega)]
        left; left; left; left; left; right; omega
      · rw [flipLocalNat_of_lt_n (by omega), flipLocalNat_of_m2 (by omega) (by omega)]
        left; left; left; left; left; left; left; left; right; omega
      · rw [flipLocalNat_of_m2 (by omega) (by omega), flipLocalNat_of_m2 (by omega) (by omega)]
        left; left; left; left; left; left; left; right; omega
      · rw [flipLocalNat_of_lt_n (by omega), flipLocalNat_of_m3 (by omega) (by omega)]
        left; left; right; omega
      · rw [flipLocalNat_of_m3 (by omega) (by omega), flipLocalNat_of_m3 (by omega) (by omega)]
        left; right; omega
      · rw [flipLocalNat_of_lt_n (by omega), flipLocalNat_of_m4 (by omega)]
        left; left; left; left; right; omega
      · rw [flipLocalNat_of_m4 (by omega), flipLocalNat_of_m4 (by omega)]
        left; left; left; right; omega
  have hfwd : ∀ a b, a < cfPairSize n → b < cfPairSize n → pairLocalAdj n adj a b = true →
      pairLocalAdj n adj (flipLocalNat n a) (flipLocalNat n b) = true := by
    intro a b ha hb hab; simp only [pairLocalAdj, Bool.or_eq_true] at hab
    rcases hab with h | h
    · exact hdir a b ha hb h
    · rw [pairLocalAdj_symm]; exact hdir b a hb ha h
  apply Bool.eq_iff_iff.mpr; refine ⟨fun h => ?_, hfwd i j hi hj⟩
  have h' := hfwd _ _ (flipLocalNat_lt n i hi) (flipLocalNat_lt n j hj) h
  rwa [flipLocalNat_involutive n i hi, flipLocalNat_involutive n j hj] at h'

/-! ### 4. Full cycle-free coding graph `cfGraphConfig` and homomorphism `mapCFPerm` -/

/-- Symmetrized irreflexive edge indicator read from a graph configuration `c`. -/
@[expose] def symEdge (c : RelationalConfiguration Language.graph ℕ) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (c.eval (adjAtom u v) || c.eval (adjAtom v u))

theorem symEdge_eq_eval {c : RelationalConfiguration Language.graph ℕ} (hc : IsSimpleGraph c)
    (u v : ℕ) : symEdge c u v = c.eval (adjAtom u v) := by
  have ⟨hsym, hloop⟩ := isSimpleGraph_iff.mp hc; dsimp only [symEdge]
  by_cases huv : u = v
  · subst huv; simp [hloop u]
  · simp [huv, hsym u v]
theorem symEdge_comm (c : RelationalConfiguration Language.graph ℕ) (u v : ℕ) :
    symEdge c u v = symEdge c v u := by
  by_cases h : u = v
  · subst h; rfl
  · simp [symEdge, h, Ne.symm h, Bool.or_comm]
theorem symEdge_perm_smul {c d : RelationalConfiguration Language.graph ℕ} {f : Equiv.Perm ℕ}
    (hf : f • c = d) (u v : ℕ) : symEdge d (f u) (f v) = symEdge c u v := by
  subst hf; simp [symEdge, f.injective.ne_iff]

/-- Adjacency relation on `CFVertex n` for the cycle-free coding of `c`. -/
@[expose] def cfVertexAdj (n : ℕ) (c : RelationalConfiguration Language.graph ℕ) :
    CFVertex n → CFVertex n → Bool
  | .dom v, .domMark w i => decide (v = w) && rmAttach n i.1
  | .domMark w i, .dom v => decide (v = w) && rmAttach n i.1
  | .domMark v i, .domMark w j => decide (v = w) && rmLocalAdj n i.1 j.1
  | .dom v, .pairGad p j =>
      (decide (v = pairU p) && decide (j.1 = 0)) || (decide (v = pairV p) && decide (j.1 = n - 1))
  | .pairGad p j, .dom v =>
      (decide (v = pairU p) && decide (j.1 = 0)) || (decide (v = pairV p) && decide (j.1 = n - 1))
  | .pairGad p i, .pairGad q j =>
      decide (p = q) && pairLocalAdj n (symEdge c (pairU p) (pairV p)) i.1 j.1
  | _, _ => false

theorem cfVertexAdj_symm (n : ℕ) (c : RelationalConfiguration Language.graph ℕ)
    (x y : CFVertex n) : cfVertexAdj n c x y = cfVertexAdj n c y x := by
  cases x <;> cases y <;> try rfl
  · simp [cfVertexAdj, eq_comm, rmLocalAdj_symm]
  · rename_i p i q j; dsimp only [cfVertexAdj]
    by_cases h : p = q <;> simp [h, eq_comm, pairLocalAdj_symm]
theorem cfVertexAdj_irrefl (n : ℕ) (hn : 4 ≤ n) (c : RelationalConfiguration Language.graph ℕ)
    (x : CFVertex n) : cfVertexAdj n c x x = false := by
  cases x with
  | dom v => rfl
  | domMark v i => simp [cfVertexAdj, rmLocalAdj_irrefl n hn]
  | pairGad p j => simp [cfVertexAdj, pairLocalAdj_irrefl n hn]

/-- Simple graph on `CFVertex n` induced by `cfVertexAdj`. -/
@[expose] def cfSimpleGraph (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) : SimpleGraph (CFVertex n) where
  Adj u v := cfVertexAdj n c u v = true
  symm := ⟨fun u v h => by rw [cfVertexAdj_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [cfVertexAdj_irrefl n hn c u] at h; cases h⟩

/-- The cycle-free coding configuration `cfGraphConfig n hn c` on `ℕ`. -/
noncomputable def cfGraphConfig (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) :
    RelationalConfiguration Language.graph ℕ :=
  ((cfSimpleGraph n hn c).comap (cfVertexEquiv n hn).symm).toRelationalConfiguration

theorem eval_adjAtom_cfGraphConfig (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (u v : ℕ) :
    (cfGraphConfig n hn c).eval (adjAtom u v) =
      cfVertexAdj n c ((cfVertexEquiv n hn).symm u) ((cfVertexEquiv n hn).symm v) := by
  apply Bool.eq_iff_iff.mpr
  simp [cfGraphConfig, SimpleGraph.eval_toRelationalConfiguration_adjAtom, cfSimpleGraph]

theorem cfGraphConfig_mem_allGraphs (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) :
    cfGraphConfig n hn c ∈ AllGraphs :=
  SimpleGraph.isSimpleGraph_toRelationalConfiguration _

/-- Action of a permutation `f : Equiv.Perm ℕ` on `CFVertex n`. -/
@[expose] def mapCFVertex (n : ℕ) (f : Equiv.Perm ℕ) : CFVertex n → CFVertex n
  | .dom v => .dom (f v)
  | .domMark v i => .domMark (f v) i
  | .pairGad p j =>
      let u' := f (pairU p)
      let v' := f (pairV p)
      .pairGad (pairIdx u' v') (if u' < v' then j else flipLocal n j)

theorem mapCFVertex_one (n : ℕ) (x : CFVertex n) : mapCFVertex n 1 x = x := by
  cases x with
  | dom v => rfl
  | domMark v i => rfl
  | pairGad p j =>
    simp [mapCFVertex, pairU_lt_pairV p, pairIdx_pairU_pairV]

theorem mapCFVertex_mul (n : ℕ) (f g : Equiv.Perm ℕ) (x : CFVertex n) :
    mapCFVertex n (f * g) x = mapCFVertex n f (mapCFVertex n g x) := by
  cases x with
  | dom v => rfl
  | domMark v i => rfl
  | pairGad p j =>
    dsimp only [mapCFVertex, Equiv.Perm.coe_mul, Function.comp_apply]
    have hne : g (pairU p) ≠ g (pairV p) := g.injective.ne (Nat.ne_of_lt (pairU_lt_pairV p))
    by_cases hlt : g (pairU p) < g (pairV p)
    · have hpu : pairU (pairIdx (g (pairU p)) (g (pairV p))) = g (pairU p) := by
        rw [pairU_pairIdx hne, min_eq_left hlt.le]
      have hpv : pairV (pairIdx (g (pairU p)) (g (pairV p))) = g (pairV p) := by
        rw [pairV_pairIdx hne, max_eq_right hlt.le]
      simp [hlt, hpu, hpv]; rfl
    · have hgt : g (pairV p) < g (pairU p) := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
      have hpu : pairU (pairIdx (g (pairU p)) (g (pairV p))) = g (pairV p) := by
        rw [pairU_pairIdx hne, min_eq_right hgt.le]
      have hpv : pairV (pairIdx (g (pairU p)) (g (pairV p))) = g (pairU p) := by
        rw [pairV_pairIdx hne, max_eq_left hgt.le]
      have hne' : f (g (pairU p)) ≠ f (g (pairV p)) := f.injective.ne hne
      simp only [hlt, ↓reduceIte, hpu, hpv, pairIdx_comm (f (g (pairV p))) (f (g (pairU p)))]
      by_cases hfg : f (g (pairU p)) < f (g (pairV p))
      · have hnot : ¬ f (g (pairV p)) < f (g (pairU p)) := by omega
        simp [hfg, hnot, flipLocal_involutive]
      · have hpos : f (g (pairV p)) < f (g (pairU p)) :=
          lt_of_le_of_ne (Nat.le_of_not_lt hfg) hne'.symm
        simp [hfg, hpos]

/-- Equivariant permutation lift `mapCFPerm n hn f : Equiv.Perm ℕ`. -/
@[expose] def mapCFPerm (n : ℕ) (hn : 4 ≤ n) (f : Equiv.Perm ℕ) : Equiv.Perm ℕ :=
  (cfVertexEquiv n hn).symm.trans
    ((Equiv.mk (mapCFVertex n f) (mapCFVertex n f⁻¹)
      (fun x => by rw [← mapCFVertex_mul, inv_mul_cancel, mapCFVertex_one])
      (fun x => by rw [← mapCFVertex_mul, mul_inv_cancel, mapCFVertex_one])).trans
      (cfVertexEquiv n hn))

theorem mapCFPerm_one (n : ℕ) (hn : 4 ≤ n) : mapCFPerm n hn 1 = 1 := by
  ext u
  simp [mapCFPerm, mapCFVertex_one]

theorem mapCFPerm_mul (n : ℕ) (hn : 4 ≤ n) (f g : Equiv.Perm ℕ) :
    mapCFPerm n hn (f * g) = mapCFPerm n hn f * mapCFPerm n hn g := by
  ext u
  simp [mapCFPerm, mapCFVertex_mul]

theorem cfVertexAdj_mapCFVertex (n : ℕ) (hn : 4 ≤ n)
    {c d : RelationalConfiguration Language.graph ℕ} {f : Equiv.Perm ℕ} (hf : f • c = d)
    (x y : CFVertex n) :
    cfVertexAdj n d (mapCFVertex n f x) (mapCFVertex n f y) = cfVertexAdj n c x y := by
  have hdom_pair : ∀ (v p : ℕ) (j : Fin (cfPairSize n)),
      cfVertexAdj n d (mapCFVertex n f (.dom v)) (mapCFVertex n f (.pairGad p j)) =
      cfVertexAdj n c (.dom v) (.pairGad p j) := by
    intro v p j
    dsimp only [mapCFVertex, cfVertexAdj]
    have hne : f (pairU p) ≠ f (pairV p) := f.injective.ne (Nat.ne_of_lt (pairU_lt_pairV p))
    by_cases hlt : f (pairU p) < f (pairV p)
    · have hpu : pairU (pairIdx (f (pairU p)) (f (pairV p))) = f (pairU p) := by
        rw [pairU_pairIdx hne, min_eq_left hlt.le]
      have hpv : pairV (pairIdx (f (pairU p)) (f (pairV p))) = f (pairV p) := by
        rw [pairV_pairIdx hne, max_eq_right hlt.le]
      simp [hlt, hpu, hpv, f.injective.eq_iff]
    · have hgt : f (pairV p) < f (pairU p) := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
      have hpu : pairU (pairIdx (f (pairU p)) (f (pairV p))) = f (pairV p) := by
        rw [pairU_pairIdx hne, min_eq_right hgt.le]
      have hpv : pairV (pairIdx (f (pairU p)) (f (pairV p))) = f (pairU p) := by
        rw [pairV_pairIdx hne, max_eq_left hgt.le]
      have h0 : (flipLocal n j).1 = 0 ↔ j.1 = n - 1 := by
        have hj := j.2; dsimp only [flipLocal, flipLocalNat, cfPairSize] at hj ⊢
        constructor <;> intro h <;> (split_ifs at h ⊢ <;> omega)
      have h1 : (flipLocal n j).1 = n - 1 ↔ j.1 = 0 := by
        have hj := j.2; dsimp only [flipLocal, flipLocalNat, cfPairSize] at hj ⊢
        constructor <;> intro h <;> (split_ifs at h ⊢ <;> omega)
      simp only [hlt, ↓reduceIte, hpu, hpv, f.injective.eq_iff]
      apply Bool.eq_iff_iff.mpr
      simp [h0, h1, or_comm]
  cases x with
  | dom v =>
    cases y with
    | dom w => rfl
    | domMark w i => simp [mapCFVertex, cfVertexAdj, f.injective.eq_iff]
    | pairGad p j => exact hdom_pair v p j
  | domMark v i =>
    cases y with
    | dom w => simp [mapCFVertex, cfVertexAdj, f.injective.eq_iff]
    | domMark w j => simp [mapCFVertex, cfVertexAdj, f.injective.eq_iff]
    | pairGad p j => rfl
  | pairGad p i =>
    cases y with
    | dom w =>
      rw [cfVertexAdj_symm, cfVertexAdj_symm n c]; exact hdom_pair w p i
    | domMark w j => rfl
    | pairGad q j =>
      dsimp only [mapCFVertex, cfVertexAdj]
      have hpeq : pairIdx (f (pairU p)) (f (pairV p)) = pairIdx (f (pairU q)) (f (pairV q)) ↔
          p = q := by
        refine ⟨fun heq => ?_, fun h => h ▸ rfl⟩
        have hnp : f (pairU p) ≠ f (pairV p) := f.injective.ne (Nat.ne_of_lt (pairU_lt_pairV p))
        have hnq : f (pairU q) ≠ f (pairV q) := f.injective.ne (Nat.ne_of_lt (pairU_lt_pairV q))
        have hmin : min (f (pairU p)) (f (pairV p)) = min (f (pairU q)) (f (pairV q)) := by
          rw [← pairU_pairIdx hnp, ← pairU_pairIdx hnq, heq]
        have hmax : max (f (pairU p)) (f (pairV p)) = max (f (pairU q)) (f (pairV q)) := by
          rw [← pairV_pairIdx hnp, ← pairV_pairIdx hnq, heq]
        have hpair : (pairU p = pairU q ∧ pairV p = pairV q) ∨
            (pairU p = pairV q ∧ pairV p = pairU q) := by
          have : (f (pairU p) = f (pairU q) ∧ f (pairV p) = f (pairV q)) ∨
              (f (pairU p) = f (pairV q) ∧ f (pairV p) = f (pairU q)) := by omega
          simpa only [f.injective.eq_iff] using this
        have hup := pairU_lt_pairV p; have huq := pairU_lt_pairV q
        have hpq_u : pairU p = pairU q := by omega
        have hpq_v : pairV p = pairV q := by omega
        rw [← pairIdx_pairU_pairV p, ← pairIdx_pairU_pairV q, hpq_u, hpq_v]
      by_cases hpq : p = q
      · subst hpq
        have hnp : f (pairU p) ≠ f (pairV p) := f.injective.ne (Nat.ne_of_lt (pairU_lt_pairV p))
        have hedge : symEdge d (pairU (pairIdx (f (pairU p)) (f (pairV p))))
            (pairV (pairIdx (f (pairU p)) (f (pairV p)))) = symEdge c (pairU p) (pairV p) := by
          rw [pairU_pairIdx hnp, pairV_pairIdx hnp]
          rcases le_total (f (pairU p)) (f (pairV p)) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle, symEdge_perm_smul hf]
          · rw [min_eq_right hle, max_eq_left hle, symEdge_comm, symEdge_perm_smul hf]
        simp only [decide_true, hedge]
        by_cases hlt : f (pairU p) < f (pairV p)
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          exact pairLocalAdj_flipLocalNat n hn _ i.2 j.2
      · have hneq : pairIdx (f (pairU p)) (f (pairV p)) ≠ pairIdx (f (pairU q)) (f (pairV q)) :=
          fun h => hpq (hpeq.mp h)
        simp [hpq, hneq]

theorem mapCFPerm_smul_cfGraphConfig (n : ℕ) (hn : 4 ≤ n)
    {c d : RelationalConfiguration Language.graph ℕ} {f : Equiv.Perm ℕ} (hf : f • c = d) :
    mapCFPerm n hn f • cfGraphConfig n hn c = cfGraphConfig n hn d := by
  ext a
  induction a using Atom.induction_adjAtom with
  | h u v =>
    rw [eval_perm_smul_adjAtom, eval_adjAtom_cfGraphConfig, eval_adjAtom_cfGraphConfig]
    have hsymm : ∀ w, (cfVertexEquiv n hn).symm ((mapCFPerm n hn f).symm w) =
        mapCFVertex n f⁻¹ ((cfVertexEquiv n hn).symm w) := fun w => by
      have hinv : (mapCFPerm n hn f)⁻¹ = mapCFPerm n hn f⁻¹ := by
        apply inv_eq_of_mul_eq_one_left
        rw [← mapCFPerm_mul, inv_mul_cancel, mapCFPerm_one]
      rw [← Equiv.Perm.inv_def, hinv]; simp [mapCFPerm]
    rw [hsymm u, hsymm v]
    exact cfVertexAdj_mapCFVertex n hn (inv_smul_eq_iff.mpr hf.symm) _ _

/-! ### 5. Cut-vertex lemma and cycle classification (`girth ≥ n`, unique `C_m`) -/

private theorem cycle_prev_ne_next {V : Type*} {k : ℕ} (hk : 3 ≤ k) {w : Fin k → V}
    (hinj : Function.Injective w) (i : Fin k) :
    w ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ ≠
    w ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  intro heq
  have h1 := congrArg Fin.val (hinj heq)
  dsimp only at h1; have hi := i.2
  have hlt1 : (i.1 + k - 1) % k = if i.1 = 0 then k - 1 else i.1 - 1 := by
    split_ifs with h0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    · rw [show i.1 + k - 1 = k + (i.1 - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
  have hlt2 : (i.1 + 1) % k = if i.1 + 1 = k then 0 else i.1 + 1 := by
    split_ifs with h0
    · rw [h0, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hlt1, hlt2] at h1; split_ifs at h1 <;> omega

private theorem cycle_prev_step {V : Type*} {adj : V → V → Bool} {k : ℕ} (hk : 3 ≤ k)
    {w : Fin k → V}
    (hstep : ∀ i : Fin k, adj (w i) (w ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = true)
    (i : Fin k) :
    adj (w ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩) (w i) = true := by
  have hs := hstep ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hm1 : ((i.1 + k - 1) % k + 1) % k = i.1 := by
    have hi := i.2
    by_cases h0 : i.1 = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k), show k - 1 + 1 = k by omega]
    · rw [show i.1 + k - 1 = k + (i.1 - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), show i.1 - 1 + 1 = i.1 by omega,
        Nat.mod_eq_of_lt hi]
  simpa only [hm1] using hs

/-- General cut-vertex lemma for a simple cycle: if every edge leaving a subset `M` lands at a
single vertex `a ∉ M`, then no simple cycle (`k ≥ 3`) can meet both `M` and `(M ∪ {a})ᶜ`. -/
theorem cycle_subset_of_cutVertex {V : Type*} {adj : V → V → Bool}
    (hsym : ∀ x y, adj x y = adj y x) {M : Set V} {a : V} (ha : a ∉ M)
    (hcut : ∀ x ∈ M, ∀ y ∉ M, adj x y = true → y = a)
    {k : ℕ} (hk : 3 ≤ k) (w : Fin k → V) (hinj : Function.Injective w)
    (hstep : ∀ i : Fin k, adj (w i) (w ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = true)
    (hM : ∃ i, w i ∈ M) : ∀ i, w i ∈ M ∨ w i = a := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hM
  obtain ⟨i₁, hi₁M, hi₁a⟩ := hnot
  -- Shift `w` cyclically so `w' 0 = w i₀ ∈ M`.
  let w' : Fin k → V := fun j => w ⟨(i₀.1 + j.1) % k, Nat.mod_lt _ (by omega)⟩
  have hw'_inj : Function.Injective w' := by
    intro x y hxy
    have h1 := congrArg Fin.val (hinj hxy)
    dsimp only at h1
    have hx := x.2; have hy := y.2; have hi := i₀.2
    apply Fin.ext
    by_cases h1x : i₀.1 + x.1 < k <;> by_cases h1y : i₀.1 + y.1 < k
    · rw [Nat.mod_eq_of_lt h1x, Nat.mod_eq_of_lt h1y] at h1; omega
    · rw [Nat.mod_eq_of_lt h1x, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h1y] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hw'_step : ∀ j : Fin k, adj (w' j) (w' ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = true := by
    intro j
    have heq : (i₀.1 + (j.1 + 1) % k) % k = ((i₀.1 + j.1) % k + 1) % k := by
      rw [Nat.add_mod i₀.1, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
        Nat.add_mod (i₀.1 + j.1), Nat.mod_eq_of_lt (by omega : 1 < k)]
    have hs := hstep ⟨(i₀.1 + j.1) % k, Nat.mod_lt _ (by omega)⟩
    simpa only [w', heq] using hs
  have hw'0 : w' ⟨0, by omega⟩ ∈ M := by
    have h0 : w' ⟨0, by omega⟩ = w i₀ := by
      dsimp only [w']; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i₀.2]
    rw [h0]; exact hi₀
  let t : ℕ := (k + i₁.1 - i₀.1) % k
  have ht_lt : t < k := Nat.mod_lt _ (by omega)
  have hw't_eq : w' ⟨t, ht_lt⟩ = w i₁ := by
    dsimp only [w', t]
    congr 1; apply Fin.ext; dsimp only
    have hi := i₀.2; have hj := i₁.2
    by_cases hle : i₀.1 ≤ i₁.1
    · have h1 : (k + i₁.1 - i₀.1) % k = i₁.1 - i₀.1 := by
        rw [show k + i₁.1 - i₀.1 = k + (i₁.1 - i₀.1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i₀.1 + (i₁.1 - i₀.1) = i₁.1 by omega, Nat.mod_eq_of_lt hj]
    · have h1 : (k + i₁.1 - i₀.1) % k = k + i₁.1 - i₀.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show i₀.1 + (k + i₁.1 - i₀.1) = k + i₁.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hj]
  have hw'tM : w' ⟨t, ht_lt⟩ ∉ M := by rw [hw't_eq]; exact hi₁M
  have hw'ta : w' ⟨t, ht_lt⟩ ≠ a := by rw [hw't_eq]; exact hi₁a
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    exact hw'tM (by convert hw'0 using 2; exact Fin.ext ht0)
  -- First exit from `M` along `0 → t`: gives `j₁ < t` with `w' j₁ = a`.
  have hex1 : ∃ j, ∃ hj : j ≤ t, w' ⟨j, lt_of_le_of_lt hj ht_lt⟩ ∉ M := ⟨t, le_rfl, hw'tM⟩
  classical
  let j₁ := Nat.find hex1
  have hj₁_spec := Nat.find_spec hex1
  have hj₁_le : j₁ ≤ t := hj₁_spec.1
  have hj₁_nmem : w' ⟨j₁, lt_of_le_of_lt hj₁_le ht_lt⟩ ∉ M := hj₁_spec.2
  have hj₁_pos : 0 < j₁ := by
    by_contra h0
    have h0' : j₁ = 0 := by omega
    exact hj₁_nmem (by convert hw'0 using 2; exact Fin.ext h0')
  have hj₁_prev : w' ⟨j₁ - 1, by omega⟩ ∈ M := by
    by_contra hnotM
    have hlt := Nat.find_min hex1 (show j₁ - 1 < j₁ by omega)
    exact hlt ⟨by omega, hnotM⟩
  have hj₁_eq_a : w' ⟨j₁, by omega⟩ = a := by
    have hs := hw'_step ⟨j₁ - 1, by omega⟩
    have hm : (j₁ - 1 + 1) % k = j₁ := by
      rw [show j₁ - 1 + 1 = j₁ by omega, Nat.mod_eq_of_lt (by omega)]
    simp only [hm] at hs
    exact hcut _ hj₁_prev _ hj₁_nmem hs
  have hj₁_lt_t : j₁ < t := by
    rcases lt_or_eq_of_le hj₁_le with hlt | heq
    · exact hlt
    · exfalso; exact hw'ta (by convert hj₁_eq_a using 2; exact Fin.ext heq.symm)
  -- Last vertex outside `M` in `[t, k)`: gives `t ≤ j₂ < k` with `w' j₂ = a`.
  have hex2 : ∃ d, d < k - t ∧ w' ⟨k - 1 - d, by omega⟩ ∉ M := by
    refine ⟨k - 1 - t, by omega, ?_⟩
    have heq : (⟨k - 1 - (k - 1 - t), by omega⟩ : Fin k) = ⟨t, ht_lt⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [heq]
  let d := Nat.find hex2
  have hd_spec := Nat.find_spec hex2
  let j₂ := k - 1 - d
  have hj₂_ge : t ≤ j₂ := by dsimp only [j₂]; omega
  have hj₂_lt : j₂ < k := by dsimp only [j₂]; omega
  have hj₂_next_M : w' ⟨(j₂ + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ M := by
    by_cases hd0 : d = 0
    · have hm : (j₂ + 1) % k = 0 := by
        dsimp only [j₂]; rw [hd0]; simp [show k - 1 + 1 = k by omega]
      convert hw'0 using 2; exact Fin.ext hm
    · have hmin := Nat.find_min hex2 (show d - 1 < d by omega)
      have hnot : ¬ (w' ⟨k - 1 - (d - 1), by omega⟩ ∉ M) := fun h => hmin ⟨by omega, h⟩
      push Not at hnot
      have hm : (j₂ + 1) % k = k - 1 - (d - 1) := by
        dsimp only [j₂]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      convert hnot using 2; exact Fin.ext hm
  have hj₂_eq_a : w' ⟨j₂, hj₂_lt⟩ = a := by
    have hs := hw'_step ⟨j₂, hj₂_lt⟩
    rw [hsym] at hs
    exact hcut _ hj₂_next_M _ hd_spec.2 hs
  have heq_fin := hw'_inj (hj₁_eq_a.trans hj₂_eq_a.symm)
  have hval := congrArg Fin.val heq_fin
  dsimp only at hval; omega

/-- Exact marker-cycle characterization predicate matching the conclusion of `cycle_in_rm_exact`. -/
@[expose] def IsMarkerCycleOf {V : Type*} (m : ℕ) (a : V) (f : Fin m → V)
    {k : ℕ} (w : Fin k → V) : Prop :=
  ∃ (hk : k = m) (i₀ : Fin k), w i₀ = a ∧
    ((∀ r (hr : r < m - 1),
        w ⟨(i₀.1 + r + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨r, by omega⟩) ∨
     (∀ r (hr : r < m - 1),
        w ⟨(i₀.1 + r + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨m - 2 - r, by omega⟩))

/-- A simple cycle (`k ≥ 3`) inside a marker `R_m` (`m ≥ 4`) together with its attachment vertex
has length EXACTLY `m`, visits the attachment vertex `a`, and visits all `m - 1` cycle vertices
`0, ..., m - 2` in either forward or reverse order. -/
theorem cycle_in_rm_exact {V : Type*} {adj : V → V → Bool}
    {m : ℕ} (hm : 4 ≤ m) {a : V} {f : Fin m → V} (_hf_inj : Function.Injective f)
    (ha_ne : ∀ i : Fin m, f i ≠ a)
    (hadj_a : ∀ i : Fin m, adj a (f i) = rmAttach m i.1 ∧ adj (f i) a = rmAttach m i.1)
    (hadj_f : ∀ i j : Fin m, adj (f i) (f j) = rmLocalAdj m i.1 j.1)
    {k : ℕ} (hk : 3 ≤ k) (w : Fin k → V) (hinj : Function.Injective w)
    (hstep : ∀ i : Fin k, adj (w i) (w ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = true)
    (hsub : ∀ i, w i = a ∨ ∃ r : Fin m, w i = f r) :
    IsMarkerCycleOf m a f w := by
  have hprev_ne_next := cycle_prev_ne_next hk hinj
  have hprev_step := cycle_prev_step hk hstep
  -- No cycle vertex can be the leaf `f ⟨m - 1, _⟩` (which has only neighbor `f 0`).
  have hno_leaf : ∀ i : Fin k, w i ≠ f ⟨m - 1, by omega⟩ := by
    intro i hwi
    have h1 := hstep i
    have h2 := hprev_step i
    rw [hwi] at h1 h2
    have hnb : ∀ v, (v = a ∨ ∃ r : Fin m, v = f r) →
        (adj (f ⟨m - 1, by omega⟩) v = true ∨ adj v (f ⟨m - 1, by omega⟩) = true) →
        v = f ⟨0, by omega⟩ := by
      intro v hv hadj
      rcases hv with rfl | ⟨r, rfl⟩
      · rcases hadj with h | h
        · rw [(hadj_a _).2] at h; simp [rmAttach] at h; omega
        · rw [(hadj_a _).1] at h; simp [rmAttach] at h; omega
      · rcases hadj with h | h <;> rw [hadj_f] at h <;>
          simp only [rmLocalAdj, rmLocalAdjDir, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at h <;>
          (have hr := r.2; congr 1; apply Fin.ext; dsimp only; omega)
    have hn1 := hnb _ (hsub _) (.inl h1)
    have hn2 := hnb _ (hsub _) (.inr h2)
    exact hprev_ne_next i (hn2.trans hn1.symm)
  -- The cycle must visit `a` (otherwise all vertices are in `0..m-2`, a path, so the max index
  -- has at most 1 neighbor inside `0..m-2`).
  have ha_mem : ∃ i₀ : Fin k, w i₀ = a := by
    by_contra hno_a
    push Not at hno_a
    have hidx : ∀ i : Fin k, ∃ r : Fin m, r.1 < m - 1 ∧ w i = f r := fun i => by
      rcases hsub i with h | ⟨r, hr⟩
      · exact absurd h (hno_a i)
      · refine ⟨r, ?_, hr⟩
        have hne : r.1 ≠ m - 1 := fun h => hno_leaf i (by rw [hr]; congr 1; exact Fin.ext h)
        omega
    choose r hr_lt hr_eq using hidx
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun i => (r i).1) hne
    have hadj_nb : ∀ j : Fin k, adj (w i_max) (w j) = true ∨ adj (w j) (w i_max) = true →
        (r j).1 + 1 = (r i_max).1 := by
      intro j hj
      have hle : (r j).1 ≤ (r i_max).1 := hi_max j (Finset.mem_univ j)
      have h1 := hr_lt i_max; have h2 := hr_lt j
      rw [hr_eq i_max, hr_eq j, hadj_f, hadj_f] at hj
      rcases hj with h | h <;>
        simp only [rmLocalAdj, rmLocalAdjDir, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at h <;> omega
    have h1 := hadj_nb _ (.inl (hstep i_max))
    have h2 := hadj_nb _ (.inr (hprev_step i_max))
    have heq : r ⟨(i_max.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ =
        r ⟨(i_max.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by omega)
    exact hprev_ne_next i_max (by rw [hr_eq, hr_eq, heq])
  obtain ⟨i₀, hi₀⟩ := ha_mem
  -- Determine `w (i₀ + 1)`: must be `f 0` or `f (m - 2)`.
  have hstep0 := hstep i₀
  rw [hi₀] at hstep0
  have h1_cases : ∃ fwd : Bool, w ⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
      f ⟨if fwd then 0 else m - 2, by cases fwd <;> simp <;> omega⟩ := by
    rcases hsub ⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ with ha1 | ⟨r, hr⟩
    · exfalso
      have heq := congrArg Fin.val (hinj (ha1.trans hi₀.symm))
      dsimp only at heq; have hi := i₀.2
      by_cases hlast : i₀.1 + 1 = k
      · rw [hlast, Nat.mod_self] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [hr, (hadj_a r).1] at hstep0
      simp only [rmAttach, Bool.or_eq_true, decide_eq_true_eq] at hstep0
      rcases hstep0 with h0 | hm2
      · exact ⟨true, by rw [hr]; congr 1; exact Fin.ext h0⟩
      · exact ⟨false, by rw [hr]; congr 1; exact Fin.ext hm2⟩
  -- Helper: unique non-leaf neighbors of `f r` (`r < m - 1`) in `R_m ∪ {a}`.
  have hnb_f : ∀ (r : Fin m) (hr : r.1 < m - 1) (v : V),
      (v = a ∨ ∃ s : Fin m, v = f s) → v ≠ f ⟨m - 1, by omega⟩ →
      adj (f r) v = true →
      (r.1 = 0 ∧ (v = a ∨ v = f ⟨1, by omega⟩)) ∨
      (0 < r.1 ∧ r.1 + 1 < m - 1 ∧ (v = f ⟨r.1 - 1, by omega⟩ ∨ v = f ⟨r.1 + 1, by omega⟩)) ∨
      (r.1 = m - 2 ∧ (v = f ⟨m - 3, by omega⟩ ∨ v = a)) := by
    intro r hr v hv hvl hadj
    rcases hv with rfl | ⟨s, rfl⟩
    · rw [(hadj_a r).2] at hadj
      simp only [rmAttach, Bool.or_eq_true, decide_eq_true_eq] at hadj
      rcases hadj with h0 | hm2
      · left; exact ⟨h0, .inl rfl⟩
      · right; right; exact ⟨hm2, .inr rfl⟩
    · rw [hadj_f] at hadj
      have hsne : s.1 ≠ m - 1 := fun h => hvl (by congr 1; exact Fin.ext h)
      have hs := s.2
      simp only [rmLocalAdj, rmLocalAdjDir, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hadj
      by_cases hr0 : r.1 = 0
      · left; refine ⟨hr0, .inr ?_⟩; congr 1; apply Fin.ext; dsimp only; omega
      · by_cases hrm2 : r.1 = m - 2
        · right; right; refine ⟨hrm2, .inl ?_⟩; congr 1; apply Fin.ext; dsimp only; omega
        · right; left; refine ⟨by omega, by omega, ?_⟩
          rcases hadj with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)
          · right; congr 1; apply Fin.ext; dsimp only; omega
          · omega
          · left; congr 1; apply Fin.ext; dsimp only; omega
          · omega
  -- Unified forward/reverse walk along `0..m-2`.
  obtain ⟨fwd, hstart⟩ := h1_cases
  let pos (r : ℕ) : ℕ := if fwd then r else m - 2 - r
  have hpos_lt : ∀ r < m - 1, pos r < m := fun r hr => by
    dsimp only [pos]; cases fwd <;> simp <;> omega
  have hwalk : ∀ r (hr : r < m - 1),
      r + 1 < k ∧
      w ⟨(i₀.1 + r + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨pos r, hpos_lt r hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      cases r with
      | zero =>
        refine ⟨by omega, ?_⟩
        convert hstart using 2
      | succ r =>
        obtain ⟨hrk, hwr⟩ := ih r (by omega) (by omega)
        let idx : Fin k := ⟨(i₀.1 + r + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hst := hstep idx
        have hidx_next : (idx.1 + 1) % k = (i₀.1 + (r + 1) + 1) % k := by
          dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
        rw [hwr] at hst
        have hne_prev := (hprev_ne_next idx).symm
        have hmod_p : (idx.1 + k - 1) % k = (i₀.1 + r) % k := by
          dsimp only [idx]
          have h1 : (i₀.1 + r + 1) % k + k - 1 = (i₀.1 + r + 1) % k + (k - 1) := by omega
          rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i₀.1 + r + 1 + (k - 1) = (i₀.1 + r) + k by omega, Nat.add_mod_right]
        have hprev_eq : w ⟨(idx.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ =
            if r = 0 then a else f ⟨pos (r - 1), hpos_lt (r - 1) (by omega)⟩ := by
          split_ifs with hr0
          · subst hr0; simpa only [hmod_p, Nat.add_zero, Nat.mod_eq_of_lt i₀.2] using hi₀
          · have hprev := (ih (r - 1) (by omega) (by omega)).2
            have hm' : (i₀.1 + r) % k = (i₀.1 + (r - 1) + 1) % k := by congr 1; omega
            simpa only [hmod_p, hm'] using hprev
        have hpos_r_lt : pos r < m - 1 := by dsimp only [pos]; cases fwd <;> simp <;> omega
        have hnb := hnb_f ⟨pos r, hpos_lt r (by omega)⟩ hpos_r_lt _ (hsub _) (hno_leaf _) hst
        have hnext_eq : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            f ⟨pos (r + 1), hpos_lt (r + 1) hr⟩ := by
          cases fwd
          · rcases hnb with ⟨h0, _⟩ | ⟨_, hlt2, h1 | h2⟩ | ⟨hrm2, h1 | h2⟩
            · dsimp only [pos] at h0; simp at h0; omega
            · convert h1 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
            · have hrne : r ≠ 0 := by
                dsimp only [pos] at hlt2; simp only [Bool.false_eq_true, ↓reduceIte] at hlt2; omega
              simp only [hrne, ↓reduceIte] at hprev_eq
              have h2' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                  f ⟨pos (r - 1), hpos_lt (r - 1) (by omega)⟩ := by
                convert h2 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
              exact absurd (h2'.trans hprev_eq.symm) hne_prev
            · dsimp only [pos] at hrm2; simp only [Bool.false_eq_true, ↓reduceIte] at hrm2
              convert h1 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
            · have hr0 : r = 0 := by
                dsimp only [pos] at hrm2; simp only [Bool.false_eq_true, ↓reduceIte] at hrm2; omega
              simp only [hr0, ↓reduceIte] at hprev_eq
              exact absurd (h2.trans hprev_eq.symm) hne_prev
          · rcases hnb with ⟨h0, h1 | h2⟩ | ⟨hgt, _, h1 | h2⟩ | ⟨hrm2, _⟩
            · have hr0 : r = 0 := by dsimp only [pos] at h0; simpa using h0
              simp only [hr0, ↓reduceIte] at hprev_eq
              exact absurd (h1.trans hprev_eq.symm) hne_prev
            · convert h2 using 2; apply Fin.ext; dsimp only [pos] at h0 ⊢; simp at h0 ⊢; omega
            · have hrne : r ≠ 0 := by dsimp only [pos] at hgt; simp only [↓reduceIte] at hgt; omega
              simp only [hrne, ↓reduceIte] at hprev_eq
              have h1' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                  f ⟨pos (r - 1), hpos_lt (r - 1) (by omega)⟩ := by
                convert h1 using 2; apply Fin.ext; dsimp only [pos]; simp
              exact absurd (h1'.trans hprev_eq.symm) hne_prev
            · convert h2 using 2; apply Fin.ext; dsimp only [pos]; simp
            · dsimp only [pos] at hrm2; simp at hrm2; omega
        have hnext_eq' : w ⟨(i₀.1 + (r + 1) + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            f ⟨pos (r + 1), hpos_lt (r + 1) hr⟩ := by simpa only [hidx_next] using hnext_eq
        refine ⟨?_, hnext_eq'⟩
        by_contra hge
        have hkeq : k = r + 2 := by omega
        have hmod0 : (i₀.1 + (r + 1) + 1) % k = i₀.1 := by
          rw [show i₀.1 + (r + 1) + 1 = i₀.1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i₀.2]
        have ha_eq : f ⟨pos (r + 1), hpos_lt (r + 1) hr⟩ = a := by
          rw [← hnext_eq']; simpa only [hmod0] using hi₀
        exact ha_ne ⟨pos (r + 1), hpos_lt (r + 1) hr⟩ ha_eq
  obtain ⟨hm_lt_k, hlast⟩ := hwalk (m - 2) (by omega)
  let idx : Fin k := ⟨(i₀.1 + (m - 2) + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hst := hstep idx; rw [hlast] at hst
  have hmod_p : (idx.1 + k - 1) % k = (i₀.1 + (m - 3) + 1) % k := by
    dsimp only [idx]
    have h1 : (i₀.1 + (m - 2) + 1) % k + k - 1 = (i₀.1 + (m - 2) + 1) % k + (k - 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i₀.1 + (m - 2) + 1 + (k - 1) = (i₀.1 + (m - 3) + 1) + k by omega, Nat.add_mod_right]
  have hprev_eq : w ⟨(idx.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ =
      f ⟨pos (m - 3), hpos_lt (m - 3) (by omega)⟩ := by
    simpa only [hmod_p] using (hwalk (m - 3) (by omega)).2
  have hnext_a : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = a := by
    have hnb := hnb_f ⟨pos (m - 2), hpos_lt (m - 2) (by omega)⟩
      (by dsimp only [pos]; cases fwd <;> simp <;> omega) _ (hsub _) (hno_leaf _) hst
    cases fwd
    · rcases hnb with ⟨_, h1 | h2⟩ | ⟨hgt, _⟩ | ⟨hrm2, _⟩
      · exact h1
      · have h2' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            f ⟨pos (m - 3), hpos_lt (m - 3) (by omega)⟩ := by
          convert h2 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
        exact absurd (h2'.trans hprev_eq.symm) (hprev_ne_next idx).symm
      · dsimp only [pos] at hgt; simp at hgt
      · dsimp only [pos] at hrm2; simp at hrm2; omega
    · rcases hnb with ⟨h0, _⟩ | ⟨_, hlt, _⟩ | ⟨_, h1 | h2⟩
      · dsimp only [pos] at h0; simp at h0; omega
      · dsimp only [pos] at hlt; simp at hlt; omega
      · have h1' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            f ⟨pos (m - 3), hpos_lt (m - 3) (by omega)⟩ := by
          convert h1 using 2; apply Fin.ext; dsimp only [pos]; simp
        exact absurd (h1'.trans hprev_eq.symm) (hprev_ne_next idx).symm
      · exact h2
  have hfin := congrArg Fin.val (hinj (hnext_a.trans hi₀.symm))
  dsimp only [idx] at hfin
  have hmod_m : ((i₀.1 + (m - 2) + 1) % k + 1) % k = (i₀.1 + m) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  rw [hmod_m] at hfin
  have hkm : k = m := by
    by_contra hne; have hlt : m < k := by omega
    have hi := i₀.2
    by_cases hsum : i₀.1 + m < k
    · rw [Nat.mod_eq_of_lt hsum] at hfin; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hfin; omega
  refine ⟨hkm, i₀, hi₀, ?_⟩
  cases fwd
  · right; intro r hr; simpa only [pos, Bool.false_eq_true, ↓reduceIte] using (hwalk r hr).2
  · left; intro r hr; simpa only [pos, ↓reduceIte] using (hwalk r hr).2

/-- Attachment vertex of `R_{n+1} #0` in pair gadget `p`. -/
@[expose] def pairMark1Att (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) : CFVertex n :=
  .pairGad p ⟨if symEdge c (pairU p) (pairV p) then 0 else 1,
    by dsimp [cfPairSize]; split_ifs <;> omega⟩

/-- Non-attachment embedding of `R_{n+1} #0` in pair gadget `p`. -/
@[expose] def pairMark1Emb (n : ℕ) (_hn : 4 ≤ n) (p : ℕ) (i : Fin (n + 1)) : CFVertex n :=
  .pairGad p ⟨n + i.1, by dsimp [cfPairSize]; omega⟩

/-- Attachment vertex of `R_{n+1} #1` in pair gadget `p`. -/
@[expose] def pairMark2Att (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) : CFVertex n :=
  .pairGad p ⟨if symEdge c (pairU p) (pairV p) then n - 1 else n - 2,
    by dsimp [cfPairSize]; split_ifs <;> omega⟩

/-- Non-attachment embedding of `R_{n+1} #1` in pair gadget `p`. -/
@[expose] def pairMark2Emb (n : ℕ) (_hn : 4 ≤ n) (p : ℕ) (i : Fin (n + 1)) : CFVertex n :=
  .pairGad p ⟨2 * n + 1 + i.1, by dsimp [cfPairSize]; omega⟩

/-- Attachment vertex of `R_{n+2} #0` in pair gadget `p`. -/
@[expose] def pairMark3Att (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) : CFVertex n :=
  .pairGad p ⟨if symEdge c (pairU p) (pairV p) then 1 else 0,
    by dsimp [cfPairSize]; split_ifs <;> omega⟩

/-- Non-attachment embedding of `R_{n+2} #0` in pair gadget `p`. -/
@[expose] def pairMark3Emb (n : ℕ) (_hn : 4 ≤ n) (p : ℕ) (i : Fin (n + 2)) : CFVertex n :=
  .pairGad p ⟨3 * n + 2 + i.1, by dsimp [cfPairSize]; omega⟩

/-- Attachment vertex of `R_{n+2} #1` in pair gadget `p`. -/
@[expose] def pairMark4Att (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) : CFVertex n :=
  .pairGad p ⟨if symEdge c (pairU p) (pairV p) then n - 2 else n - 1,
    by dsimp [cfPairSize]; split_ifs <;> omega⟩

/-- Non-attachment embedding of `R_{n+2} #1` in pair gadget `p`. -/
@[expose] def pairMark4Emb (n : ℕ) (_hn : 4 ≤ n) (p : ℕ) (i : Fin (n + 2)) : CFVertex n :=
  .pairGad p ⟨4 * n + 4 + i.1, by dsimp [cfPairSize]; omega⟩

theorem pairLocalAdj_marker_helper (n : ℕ) (hn : 4 ≤ n) (adj : Bool)
    {off m att : ℕ}
    (hspec :
      (off = n ∧ m = n + 1 ∧ att = if adj then 0 else 1) ∨
      (off = 2 * n + 1 ∧ m = n + 1 ∧ att = if adj then n - 1 else n - 2) ∨
      (off = 3 * n + 2 ∧ m = n + 2 ∧ att = if adj then 1 else 0) ∨
      (off = 4 * n + 4 ∧ m = n + 2 ∧ att = if adj then n - 2 else n - 1)) :
    (∀ i < m, ∀ j, (j < off ∨ off + m ≤ j) →
      pairLocalAdj n adj (off + i) j = true → j = att) ∧
    (∀ i < m, pairLocalAdj n adj att (off + i) = rmAttach m i) ∧
    (∀ i < m, ∀ j < m, pairLocalAdj n adj (off + i) (off + j) = rmLocalAdj m i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj hadj
    rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · cases adj <;>
      simp only [pairLocalAdj, pairLocalAdjDir, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true] at hadj ⊢ <;> omega
  · intro i hi
    have h1 : pairLocalAdjDir n adj att (off + i) = rmAttach m i := by
      apply Bool.eq_iff_iff.mpr
      rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · cases adj <;>
        simp only [pairLocalAdjDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          ↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel_left] <;>
        constructor <;> intro h
        all_goals first
          | (rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
              first | exact h.2 | omega)
          | (left; left; left; left; left; left; left; right;
              exact ⟨⟨⟨trivial, by omega⟩, by omega⟩, h⟩)
          | (left; left; left; left; left; right; exact ⟨⟨⟨trivial, by omega⟩, by omega⟩, h⟩)
          | (left; left; left; right; exact ⟨⟨⟨trivial, by omega⟩, by omega⟩, h⟩)
          | (left; right; exact ⟨⟨⟨trivial, by omega⟩, by omega⟩, h⟩)
    have h2 : pairLocalAdjDir n adj (off + i) att = false := by
      rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · cases adj <;>
        simp only [pairLocalAdjDir, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, ↓reduceIte, Bool.false_eq_true] <;> omega
    simp only [pairLocalAdj, h1, h2, Bool.or_false]
  · intro i hi j hj
    have hdir : ∀ a b, a < m → b < m →
        pairLocalAdjDir n adj (off + a) (off + b) = rmLocalAdjDir m a b := by
      intro a b ha hb
      apply Bool.eq_iff_iff.mpr
      rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · cases adj <;>
        simp only [pairLocalAdjDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          ↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel_left] <;>
        constructor <;> intro h
        all_goals first
          | (rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
              first | exact h.2 | omega)
          | (left; left; left; left; left; left; right;
              exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, h⟩)
          | (left; left; left; left; right;
              exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, h⟩)
          | (left; left; right; exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, h⟩)
          | (right; exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, h⟩)
    simp only [pairLocalAdj, rmLocalAdj, hdir i j hi hj, hdir j i hj hi]

/-- Every simple cycle of length `3 ≤ k ≤ n + 2` in `cfGraphConfig n hn c` is the cycle `C_m`
of a single rigid marker `R_m` (`m ∈ {n, n + 1, n + 2}`). -/
theorem cfGraph_cycle_in_marker (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n + 2)
    (w : Fin k → CFVertex n) (hinj : Function.Injective w)
    (hstep : ∀ i : Fin k,
      cfVertexAdj n c (w i) (w ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = true) :
    (∃ v, IsMarkerCycleOf n (.dom v) (.domMark v) w) ∨
    (∃ p, IsMarkerCycleOf (n + 1) (pairMark1Att n hn c p) (pairMark1Emb n hn p) w) ∨
    (∃ p, IsMarkerCycleOf (n + 1) (pairMark2Att n hn c p) (pairMark2Emb n hn p) w) ∨
    (∃ p, IsMarkerCycleOf (n + 2) (pairMark3Att n hn c p) (pairMark3Emb n hn p) w) ∨
    (∃ p, IsMarkerCycleOf (n + 2) (pairMark4Att n hn c p) (pairMark4Emb n hn p) w) := by
  -- Helper for the 4 pair-gadget markers.
  have hpair_case : ∀ (p off m att : ℕ) (hm : 4 ≤ m)
      (hatt_lt : att < cfPairSize n) (hoff_lt : off + m ≤ cfPairSize n)
      (hspec :
        (off = n ∧ m = n + 1 ∧ att = if symEdge c (pairU p) (pairV p) then 0 else 1) ∨
        (off = 2 * n + 1 ∧ m = n + 1 ∧
          att = if symEdge c (pairU p) (pairV p) then n - 1 else n - 2) ∨
        (off = 3 * n + 2 ∧ m = n + 2 ∧ att = if symEdge c (pairU p) (pairV p) then 1 else 0) ∨
        (off = 4 * n + 4 ∧ m = n + 2 ∧
          att = if symEdge c (pairU p) (pairV p) then n - 2 else n - 1))
      (hmem : ∃ i : Fin k, ∃ r : Fin m, w i = .pairGad p ⟨off + r.1, by omega⟩),
      IsMarkerCycleOf m (.pairGad p ⟨att, hatt_lt⟩)
        (fun r : Fin m => .pairGad p ⟨off + r.1, by omega⟩) w := by
    intro p off m att hm hatt_lt hoff_lt hspec hmem
    obtain ⟨hcut_loc, hatt_loc, hint_loc⟩ :=
      pairLocalAdj_marker_helper n hn (symEdge c (pairU p) (pairV p)) hspec
    have hatt_out : att < off := by
      rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (cases symEdge c (pairU p) (pairV p) <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
    let f : Fin m → CFVertex n := fun r => .pairGad p ⟨off + r.1, by omega⟩
    let M : Set (CFVertex n) := Set.range f
    have ha_nmem : CFVertex.pairGad p ⟨att, hatt_lt⟩ ∉ M := by
      rintro ⟨r, hr⟩
      injection hr with _ hfin
      have hv := congrArg Fin.val hfin; dsimp only at hv; omega
    have hcut : ∀ x ∈ M, ∀ y ∉ M, cfVertexAdj n c x y = true →
        y = .pairGad p ⟨att, hatt_lt⟩ := by
      rintro _ ⟨r, rfl⟩ y hy hadj
      cases y with
      | dom v =>
        dsimp only [f, cfVertexAdj] at hadj
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
        rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          omega
      | domMark v j => simp [f, cfVertexAdj] at hadj
      | pairGad q j =>
        dsimp only [f, cfVertexAdj] at hadj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
        obtain ⟨rfl, hloc⟩ := hadj
        have hj_out : j.1 < off ∨ off + m ≤ j.1 := by
          by_contra hnot
          apply hy
          exact ⟨⟨j.1 - off, by omega⟩, by dsimp [f]; congr 1; apply Fin.ext; dsimp only; omega⟩
        have hjeq := hcut_loc r.1 r.2 j.1 hj_out hloc
        congr 1; exact Fin.ext hjeq
    have hsub0 := cycle_subset_of_cutVertex (cfVertexAdj_symm n c) ha_nmem hcut hk3 w hinj hstep
      (by obtain ⟨i, r, hr⟩ := hmem; exact ⟨i, r, hr.symm⟩)
    have hsub : ∀ i, w i = .pairGad p ⟨att, hatt_lt⟩ ∨ ∃ r : Fin m, w i = f r := fun i => by
      rcases hsub0 i with ⟨r, hr⟩ | ha
      · exact .inr ⟨r, hr.symm⟩
      · exact .inl ha
    exact cycle_in_rm_exact hm
      (fun r s h => by
        injection h with _ hfin
        have hv := congrArg Fin.val hfin; dsimp only at hv; exact Fin.ext (by omega))
      (fun r h => ha_nmem ⟨r, h⟩)
      (fun r => by
        have h1 : cfVertexAdj n c (.pairGad p ⟨att, hatt_lt⟩) (f r) = rmAttach m r.1 := by
          simpa [f, cfVertexAdj] using hatt_loc r.1 r.2
        exact ⟨h1, by rw [cfVertexAdj_symm]; exact h1⟩)
      (fun r s => by simpa [f, cfVertexAdj] using hint_loc r.1 r.2 s.1 s.2)
      hk3 w hinj hstep hsub
  -- Case split on whether `w` hits any marker vertex.
  by_cases hdomM : ∃ i : Fin k, ∃ v : ℕ, ∃ r : Fin n, w i = .domMark v r
  · obtain ⟨i, v, r, hwi⟩ := hdomM
    left; refine ⟨v, ?_⟩
    let M : Set (CFVertex n) := Set.range (CFVertex.domMark v)
    have ha_nmem : CFVertex.dom v ∉ M := by rintro ⟨s, hs⟩; cases hs
    have hcut : ∀ x ∈ M, ∀ y ∉ M, cfVertexAdj n c x y = true → y = .dom v := by
      rintro _ ⟨s, rfl⟩ y hy hadj
      cases y with
      | dom u =>
        simp only [cfVertexAdj, Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact congrArg CFVertex.dom hadj.1
      | domMark u t =>
        simp only [cfVertexAdj, Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact absurd ⟨t, by rw [hadj.1]⟩ hy
      | pairGad p j => simp [cfVertexAdj] at hadj
    have hsub0 := cycle_subset_of_cutVertex (cfVertexAdj_symm n c) ha_nmem hcut hk3 w hinj hstep
      ⟨i, r, hwi.symm⟩
    have hsub : ∀ j, w j = .dom v ∨ ∃ s : Fin n, w j = .domMark v s := fun j => by
      rcases hsub0 j with ⟨s, hs⟩ | ha
      · exact .inr ⟨s, hs.symm⟩
      · exact .inl ha
    exact cycle_in_rm_exact hn
      (fun r s h => by injection h)
      (fun r h => by cases h)
      (fun r => by simp [cfVertexAdj])
      (fun r s => by simp [cfVertexAdj])
      hk3 w hinj hstep hsub
  · by_cases hpairM : ∃ i : Fin k, ∃ p : ℕ, ∃ j : Fin (cfPairSize n),
        n ≤ j.1 ∧ w i = .pairGad p j
    · obtain ⟨i, p, j, hjn, hwi⟩ := hpairM
      have hj_lt : j.1 < cfPairSize n := j.2
      dsimp only [cfPairSize] at hj_lt
      by_cases h1 : j.1 < 2 * n + 1
      · right; left; refine ⟨p, ?_⟩
        exact hpair_case p n (n + 1) _ (by omega) (by dsimp [cfPairSize]; split_ifs <;> omega)
          (by dsimp [cfPairSize]; omega) (.inl ⟨rfl, rfl, rfl⟩)
          ⟨i, ⟨j.1 - n, by omega⟩, by rw [hwi]; congr 1; apply Fin.ext; dsimp only; omega⟩
      · by_cases h2 : j.1 < 3 * n + 2
        · right; right; left; refine ⟨p, ?_⟩
          exact hpair_case p (2 * n + 1) (n + 1) _ (by omega)
            (by dsimp [cfPairSize]; split_ifs <;> omega) (by dsimp [cfPairSize]; omega)
            (.inr (.inl ⟨rfl, rfl, rfl⟩))
            ⟨i, ⟨j.1 - (2 * n + 1), by omega⟩,
              by rw [hwi]; congr 1; apply Fin.ext; dsimp only; omega⟩
        · by_cases h3 : j.1 < 4 * n + 4
          · right; right; right; left; refine ⟨p, ?_⟩
            exact hpair_case p (3 * n + 2) (n + 2) _ (by omega)
              (by dsimp [cfPairSize]; split_ifs <;> omega) (by dsimp [cfPairSize]; omega)
              (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
              ⟨i, ⟨j.1 - (3 * n + 2), by omega⟩,
                by rw [hwi]; congr 1; apply Fin.ext; dsimp only; omega⟩
          · right; right; right; right; refine ⟨p, ?_⟩
            exact hpair_case p (4 * n + 4) (n + 2) _ (by omega)
              (by dsimp [cfPairSize]; split_ifs <;> omega) (by dsimp [cfPairSize]; omega)
              (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
              ⟨i, ⟨j.1 - (4 * n + 4), by omega⟩,
                by rw [hwi]; congr 1; apply Fin.ext; dsimp only; omega⟩
    · -- Otherwise, every vertex of `w` is either `.dom v` or `.pairGad p j` with `j.1 < n`.
      exfalso
      push Not at hdomM hpairM
      have hdom_or_path : ∀ i : Fin k,
          (∃ v, w i = .dom v) ∨ (∃ p, ∃ j : Fin (cfPairSize n), j.1 < n ∧ w i = .pairGad p j) := by
        intro i
        cases hwi : w i with
        | dom v => exact .inl ⟨v, rfl⟩
        | domMark v r => exact absurd hwi (hdomM i v r)
        | pairGad p j =>
          refine .inr ⟨p, j, ?_, rfl⟩
          by_contra hge
          exact hpairM i p j (by omega) hwi
      have hprev_ne_next := cycle_prev_ne_next hk3 hinj
      have hprev_step := cycle_prev_step hk3 hstep
      -- Helper: adjacency between two path vertices (`j₁, j₂ < n`).
      have hpath_adj : ∀ {p q : ℕ} {j₁ j₂ : Fin (cfPairSize n)}, j₁.1 < n → j₂.1 < n →
          cfVertexAdj n c (.pairGad p j₁) (.pairGad q j₂) = true →
          p = q ∧ (j₂.1 = j₁.1 + 1 ∨ j₁.1 = j₂.1 + 1) := by
        intro p q j₁ j₂ hj₁ hj₂ hadj
        dsimp only [cfVertexAdj] at hadj
        cases symEdge c (pairU p) (pairV p) <;>
        · simp only [pairLocalAdj, pairLocalAdjDir, rmAttach, rmLocalAdjDir,
            Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadj
          exact ⟨hadj.1, by omega⟩
      -- Step 1: `w` must visit some `.dom v₀`.
      have hdom_mem : ∃ i₀ : Fin k, ∃ v₀ : ℕ, w i₀ = .dom v₀ := by
        by_contra hnodom; push Not at hnodom
        have hidx : ∀ i : Fin k, ∃ p, ∃ j : Fin (cfPairSize n), j.1 < n ∧ w i = .pairGad p j :=
          fun i => (hdom_or_path i).elim (fun ⟨v, hv⟩ => absurd hv (hnodom i v)) id
        choose ps js hjs_lt hjs_eq using hidx
        have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun i => (js i).1) hne
        have hnb : ∀ l : Fin k, cfVertexAdj n c (w i_max) (w l) = true →
            ps l = ps i_max ∧ (js l).1 + 1 = (js i_max).1 := by
          intro l hl; rw [hjs_eq i_max, hjs_eq l] at hl
          obtain ⟨hp, hj⟩ := hpath_adj (hjs_lt i_max) (hjs_lt l) hl
          have hle : (js l).1 ≤ (js i_max).1 := hi_max l (Finset.mem_univ l)
          exact ⟨hp.symm, by omega⟩
        have h1 := hnb _ (hstep i_max)
        have h2 := hnb _ (by rw [cfVertexAdj_symm]; exact hprev_step i_max)
        exact hprev_ne_next i_max (by
          rw [hjs_eq, hjs_eq, h2.1.trans h1.1.symm]; congr 1; exact Fin.ext (by omega))
      obtain ⟨i₀, v₀, hi₀⟩ := hdom_mem
      -- Step 2: `w (i₀ + 1)` is `.pairGad p₀ 0` (with `v₀ = pairU p₀`) or `.pairGad p₀ (n - 1)`.
      have hst0 := hstep i₀; rw [hi₀] at hst0
      have hstart : ∃ (p₀ : ℕ) (fwd : Bool),
          v₀ = (if fwd then pairU p₀ else pairV p₀) ∧
          w ⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            .pairGad p₀ ⟨if fwd then 0 else n - 1,
              by dsimp [cfPairSize]; split_ifs <;> omega⟩ := by
        rcases hdom_or_path ⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ with ⟨u, hu⟩ | ⟨p₀, j, _, hj⟩
        · rw [hu] at hst0; simp [cfVertexAdj] at hst0
        · rw [hj] at hst0
          simp only [cfVertexAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst0
          rcases hst0 with ⟨hv, hj0⟩ | ⟨hv, hjn1⟩
          · exact ⟨p₀, true, hv, by rw [hj]; congr 1; exact Fin.ext hj0⟩
          · exact ⟨p₀, false, hv, by rw [hj]; congr 1; exact Fin.ext hjn1⟩
      -- Helper: unique neighbors of `.pairGad p₀ j` (`j < n`) among `.dom` / path vertices.
      have hnb_path : ∀ (p₀ : ℕ) (r : ℕ) (hr : r < n) (y : CFVertex n),
          ((∃ v, y = .dom v) ∨ (∃ q, ∃ j : Fin (cfPairSize n), j.1 < n ∧ y = .pairGad q j)) →
          cfVertexAdj n c (.pairGad p₀ ⟨r, by dsimp [cfPairSize]; omega⟩) y = true →
          (r = 0 ∧ (y = .dom (pairU p₀) ∨
            y = .pairGad p₀ ⟨1, by dsimp [cfPairSize]; omega⟩)) ∨
          (0 < r ∧ r + 1 < n ∧
            (y = .pairGad p₀ ⟨r - 1, by dsimp [cfPairSize]; omega⟩ ∨
             y = .pairGad p₀ ⟨r + 1, by dsimp [cfPairSize]; omega⟩)) ∨
          (r = n - 1 ∧
            (y = .pairGad p₀ ⟨n - 2, by dsimp [cfPairSize]; omega⟩ ∨ y = .dom (pairV p₀))) := by
        intro p₀ r hr y hy hadj
        rcases hy with ⟨v, rfl⟩ | ⟨q, j, hj, rfl⟩
        · simp only [cfVertexAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
          rcases hadj with ⟨rfl, h0⟩ | ⟨rfl, hn1⟩
          · exact .inl ⟨h0, .inl rfl⟩
          · exact .inr (.inr ⟨hn1, .inr rfl⟩)
        · obtain ⟨rfl, hstep_j⟩ := hpath_adj hr hj hadj
          dsimp only at hstep_j
          by_cases hr0 : r = 0
          · left; refine ⟨hr0, .inr ?_⟩; congr 1; apply Fin.ext; dsimp only; omega
          · by_cases hrn : r = n - 1
            · right; right; refine ⟨hrn, .inl ?_⟩; congr 1; apply Fin.ext; dsimp only; omega
            · right; left; refine ⟨by omega, by omega, ?_⟩
              rcases hstep_j with h | h
              · right; congr 1; apply Fin.ext; dsimp only; omega
              · left; congr 1; apply Fin.ext; dsimp only; omega
      -- Unified forward/reverse path traversal across `pairGad p₀`.
      obtain ⟨p₀, fwd, hv₀, h1⟩ := hstart
      let pos (r : ℕ) : ℕ := if fwd then r else n - 1 - r
      have hpos_lt : ∀ r < n, pos r < cfPairSize n := fun r hr => by
        dsimp only [pos, cfPairSize]; cases fwd <;> simp <;> omega
      have hwalk : ∀ r (hr : r < n),
          r + 1 < k ∧ w ⟨(i₀.1 + r + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            .pairGad p₀ ⟨pos r, hpos_lt r hr⟩ := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hr
          cases r with
          | zero =>
            refine ⟨by omega, ?_⟩
            convert h1 using 2
          | succ r =>
            obtain ⟨hrk, hwr⟩ := ih r (by omega) (by omega)
            let idx : Fin k := ⟨(i₀.1 + r + 1) % k, Nat.mod_lt _ (by omega)⟩
            have hst := hstep idx
            have hidx_next : (idx.1 + 1) % k = (i₀.1 + (r + 1) + 1) % k := by
              dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
            rw [hwr] at hst
            have hne_prev := (hprev_ne_next idx).symm
            have hmod_p : (idx.1 + k - 1) % k = (i₀.1 + r) % k := by
              dsimp only [idx]
              have h1' : (i₀.1 + r + 1) % k + k - 1 = (i₀.1 + r + 1) % k + (k - 1) := by omega
              rw [h1', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show i₀.1 + r + 1 + (k - 1) = (i₀.1 + r) + k by omega, Nat.add_mod_right]
            have hprev_eq : w ⟨(idx.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ =
                if r = 0 then .dom v₀
                else .pairGad p₀ ⟨pos (r - 1), hpos_lt (r - 1) (by omega)⟩ := by
              split_ifs with hr0
              · subst hr0; simpa only [hmod_p, Nat.add_zero, Nat.mod_eq_of_lt i₀.2] using hi₀
              · have hprev := (ih (r - 1) (by omega) (by omega)).2
                have hm' : (i₀.1 + r) % k = (i₀.1 + (r - 1) + 1) % k := by congr 1; omega
                simpa only [hmod_p, hm'] using hprev
            have hpos_r_lt : pos r < n := by dsimp only [pos]; cases fwd <;> simp <;> omega
            have hnb := hnb_path p₀ (pos r) hpos_r_lt _ (hdom_or_path _) hst
            have hnext_eq : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                .pairGad p₀ ⟨pos (r + 1), hpos_lt (r + 1) hr⟩ := by
              cases fwd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hv₀
                rcases hnb with ⟨h0, _⟩ | ⟨_, hlt2, h2 | h3⟩ | ⟨hrn, h2 | h3⟩
                · dsimp only [pos] at h0; simp at h0; omega
                · convert h2 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
                · have hrne : r ≠ 0 := by
                    dsimp only [pos] at hlt2
                    simp only [Bool.false_eq_true, ↓reduceIte] at hlt2; omega
                  simp only [hrne, ↓reduceIte] at hprev_eq
                  have h3' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                      .pairGad p₀ ⟨pos (r - 1), hpos_lt (r - 1) (by omega)⟩ := by
                    convert h3 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
                  exact absurd (h3'.trans hprev_eq.symm) hne_prev
                · dsimp only [pos] at hrn; simp only [Bool.false_eq_true, ↓reduceIte] at hrn
                  convert h2 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
                · have hr0 : r = 0 := by
                    dsimp only [pos] at hrn
                    simp only [Bool.false_eq_true, ↓reduceIte] at hrn; omega
                  simp only [hr0, ↓reduceIte, hv₀] at hprev_eq
                  exact absurd (h3.trans hprev_eq.symm) hne_prev
              · simp only [↓reduceIte] at hv₀
                rcases hnb with ⟨h0, h2 | h3⟩ | ⟨hgt, _, h2 | h3⟩ | ⟨hrn, _⟩
                · have hr0 : r = 0 := by dsimp only [pos] at h0; simpa using h0
                  simp only [hr0, ↓reduceIte, hv₀] at hprev_eq
                  exact absurd (h2.trans hprev_eq.symm) hne_prev
                · convert h3 using 2; apply Fin.ext; dsimp only [pos] at h0 ⊢; simp at h0 ⊢; omega
                · have hrne : r ≠ 0 := by
                    dsimp only [pos] at hgt; simp only [↓reduceIte] at hgt; omega
                  simp only [hrne, ↓reduceIte] at hprev_eq
                  have h2' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                      .pairGad p₀ ⟨pos (r - 1), hpos_lt (r - 1) (by omega)⟩ := by
                    convert h2 using 2; apply Fin.ext; dsimp only [pos]; simp
                  exact absurd (h2'.trans hprev_eq.symm) hne_prev
                · convert h3 using 2; apply Fin.ext; dsimp only [pos]; simp
                · dsimp only [pos] at hrn; simp at hrn; omega
            have hnext_eq' : w ⟨(i₀.1 + (r + 1) + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                .pairGad p₀ ⟨pos (r + 1), hpos_lt (r + 1) hr⟩ := by
              simpa only [hidx_next] using hnext_eq
            refine ⟨?_, hnext_eq'⟩
            by_contra hge
            have hkeq : k = r + 2 := by omega
            have hmod0 : (i₀.1 + (r + 1) + 1) % k = i₀.1 := by
              rw [show i₀.1 + (r + 1) + 1 = i₀.1 + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt i₀.2]
            have heq : CFVertex.pairGad p₀ ⟨pos (r + 1), hpos_lt (r + 1) hr⟩ = .dom v₀ := by
              rw [← hnext_eq']; simpa only [hmod0] using hi₀
            cases heq
      obtain ⟨hn_lt_k, hlast⟩ := hwalk (n - 1) (by omega)
      let idx : Fin k := ⟨(i₀.1 + (n - 1) + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hst := hstep idx; rw [hlast] at hst
      have hmod_p : (idx.1 + k - 1) % k = (i₀.1 + (n - 2) + 1) % k := by
        dsimp only [idx]
        have h1' : (i₀.1 + (n - 1) + 1) % k + k - 1 =
            (i₀.1 + (n - 1) + 1) % k + (k - 1) := by omega
        rw [h1', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i₀.1 + (n - 1) + 1 + (k - 1) = (i₀.1 + (n - 2) + 1) + k by omega, Nat.add_mod_right]
      have hprev_eq : w ⟨(idx.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ =
          .pairGad p₀ ⟨pos (n - 2), hpos_lt (n - 2) (by omega)⟩ := by
        simpa only [hmod_p] using (hwalk (n - 2) (by omega)).2
      let v₁ : ℕ := if fwd then pairV p₀ else pairU p₀
      have hnext_dom : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = .dom v₁ := by
        have hnb := hnb_path p₀ (pos (n - 1))
          (by dsimp only [pos]; cases fwd <;> simp <;> omega) _ (hdom_or_path _) hst
        cases fwd
        · rcases hnb with ⟨_, h2 | h3⟩ | ⟨hgt, _⟩ | ⟨hrn, _⟩
          · exact h2
          · have h3' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                .pairGad p₀ ⟨pos (n - 2), hpos_lt (n - 2) (by omega)⟩ := by
              convert h3 using 2; apply Fin.ext; dsimp only [pos]; simp; omega
            exact absurd (h3'.trans hprev_eq.symm) (hprev_ne_next idx).symm
          · dsimp only [pos] at hgt; simp at hgt
          · dsimp only [pos] at hrn; simp at hrn; omega
        · rcases hnb with ⟨h0, _⟩ | ⟨_, hlt, _⟩ | ⟨_, h2 | h3⟩
          · dsimp only [pos] at h0; simp at h0; omega
          · dsimp only [pos] at hlt; simp at hlt; omega
          · have h2' : w ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ =
                .pairGad p₀ ⟨pos (n - 2), hpos_lt (n - 2) (by omega)⟩ := by
              convert h2 using 2; apply Fin.ext; dsimp only [pos]; simp
            exact absurd (h2'.trans hprev_eq.symm) (hprev_ne_next idx).symm
          · exact h3
      have hne_dom : (CFVertex.dom v₁ : CFVertex n) ≠ .dom v₀ := by
        intro h; injection h with h'; have := pairU_lt_pairV p₀
        dsimp only [v₁] at h'; cases fwd <;> simp at hv₀ h' <;> omega
      have hk_gt : n + 1 < k := by
        by_contra hle; have hkeq : k = n + 1 := by omega
        have hmod0 : (idx.1 + 1) % k = i₀.1 := by
          dsimp only [idx]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i₀.1 + (n - 1) + 1 + 1 = i₀.1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i₀.2]
        exact hne_dom (by rw [← hnext_dom]; simpa only [hmod0] using hi₀)
      have hkeq : k = n + 2 := by omega
      let idx2 : Fin k := ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hst2 := hstep idx2
      have hmod0 : (idx2.1 + 1) % k = i₀.1 := by
        dsimp only [idx2, idx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (i₀.1 + (n - 1) + 1) % k + 1 + 1 = (i₀.1 + (n - 1) + 1) % k + 2 by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i₀.1 + (n - 1) + 1 + 2 = i₀.1 + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i₀.2]
      have hi2 : (⟨(idx2.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ := Fin.ext hmod0
      rw [hi2, hi₀] at hst2
      have hst2' : cfVertexAdj n c (.dom v₁) (.dom v₀) = true := by
        simpa only [idx2, hnext_dom] using hst2
      simp [cfVertexAdj] at hst2'

section API
variable (n : ℕ) (hn : 4 ≤ n) (c : RelationalConfiguration Language.graph ℕ)
theorem cfPairSize_eq : cfPairSize n = 5 * n + 6 := rfl
theorem cfVertexEquiv_domMark (v : ℕ) (i : Fin n) :
    cfVertexEquiv n hn (.domMark v i) = 3 * (v * n + i.1) + 1 := rfl
theorem cfVertexEquiv_pairGad (p : ℕ) (j : Fin (cfPairSize n)) :
    cfVertexEquiv n hn (.pairGad p j) = 3 * (p * cfPairSize n + j.1) + 2 := rfl
theorem cfVertexEquiv_symm_eq (u : ℕ) : (cfVertexEquiv n hn).symm u =
    if u % 3 = 0 then .dom (u / 3) else if u % 3 = 1 then
      .domMark ((u / 3) / n) ⟨(u / 3) % n, Nat.mod_lt _ (by omega)⟩
    else .pairGad ((u / 3) / cfPairSize n)
      ⟨(u / 3) % cfPairSize n, Nat.mod_lt _ (by dsimp [cfPairSize]; omega)⟩ := rfl
theorem rmAttach_eq (m i : ℕ) : rmAttach m i = (decide (i = 0) || decide (i = m - 2)) := rfl
theorem rmLocalAdjDir_eq (m i j : ℕ) :
    rmLocalAdjDir m i j =
      ((decide (i + 1 < m - 1) && decide (j = i + 1)) || (decide (i = 0) && decide (j = m - 1))) :=
  rfl
theorem rmLocalAdj_eq (m i j : ℕ) :
    rmLocalAdj m i j = (rmLocalAdjDir m i j || rmLocalAdjDir m j i) := rfl
theorem flipLocalNat_eq (j : ℕ) :
    flipLocalNat n j = if j < n then n - 1 - j else if j < 2 * n + 1 then j + (n + 1)
      else if j < 3 * n + 2 then j - (n + 1) else if j < 4 * n + 4 then j + (n + 2)
      else j - (n + 2) := rfl
theorem flipLocal_val (j : Fin (cfPairSize n)) : (flipLocal n j).1 = flipLocalNat n j.1 := rfl
theorem pairLocalAdj_eq (adj : Bool) (i j : ℕ) :
    pairLocalAdj n adj i j = (pairLocalAdjDir n adj i j || pairLocalAdjDir n adj j i) := rfl
theorem pairLocalAdjDir_eq (adj : Bool) (i j : ℕ) :
    pairLocalAdjDir n adj i j =
      ((decide (i + 1 < n) && decide (j = i + 1)) ||
      (decide (i = if adj then 0 else 1) && decide (n ≤ j) && decide (j < 2 * n + 1) &&
        rmAttach (n + 1) (j - n)) ||
      (decide (n ≤ i) && decide (i < 2 * n + 1) && decide (n ≤ j) && decide (j < 2 * n + 1) &&
        rmLocalAdjDir (n + 1) (i - n) (j - n)) ||
      (decide (i = if adj then n - 1 else n - 2) && decide (2 * n + 1 ≤ j) &&
        decide (j < 3 * n + 2) && rmAttach (n + 1) (j - (2 * n + 1))) ||
      (decide (2 * n + 1 ≤ i) && decide (i < 3 * n + 2) && decide (2 * n + 1 ≤ j) &&
        decide (j < 3 * n + 2) && rmLocalAdjDir (n + 1) (i - (2 * n + 1)) (j - (2 * n + 1))) ||
      (decide (i = if adj then 1 else 0) && decide (3 * n + 2 ≤ j) && decide (j < 4 * n + 4) &&
        rmAttach (n + 2) (j - (3 * n + 2))) ||
      (decide (3 * n + 2 ≤ i) && decide (i < 4 * n + 4) && decide (3 * n + 2 ≤ j) &&
        decide (j < 4 * n + 4) && rmLocalAdjDir (n + 2) (i - (3 * n + 2)) (j - (3 * n + 2))) ||
      (decide (i = if adj then n - 2 else n - 1) && decide (4 * n + 4 ≤ j) &&
        decide (j < 5 * n + 6) && rmAttach (n + 2) (j - (4 * n + 4))) ||
      (decide (4 * n + 4 ≤ i) && decide (i < 5 * n + 6) && decide (4 * n + 4 ≤ j) &&
        decide (j < 5 * n + 6) && rmLocalAdjDir (n + 2) (i - (4 * n + 4)) (j - (4 * n + 4)))) := rfl
theorem symEdge_eq (u v : ℕ) :
    symEdge c u v = (decide (u ≠ v) && (c.eval (adjAtom u v) || c.eval (adjAtom v u))) := rfl
theorem cfVertexAdj_dom_dom (u v : ℕ) : cfVertexAdj n c (.dom u) (.dom v) = false := rfl
theorem cfVertexAdj_dom_domMark (v w : ℕ) (i : Fin n) :
    cfVertexAdj n c (.dom v) (.domMark w i) = (decide (v = w) && rmAttach n i.1) := rfl
theorem cfVertexAdj_domMark_dom (w : ℕ) (i : Fin n) (v : ℕ) :
    cfVertexAdj n c (.domMark w i) (.dom v) = (decide (v = w) && rmAttach n i.1) := rfl
theorem cfVertexAdj_domMark_domMark (v : ℕ) (i : Fin n) (w : ℕ) (j : Fin n) :
    cfVertexAdj n c (.domMark v i) (.domMark w j) = (decide (v = w) && rmLocalAdj n i.1 j.1) := rfl
theorem cfVertexAdj_dom_pairGad (v p : ℕ) (j : Fin (cfPairSize n)) :
    cfVertexAdj n c (.dom v) (.pairGad p j) =
      ((decide (v = pairU p) && decide (j.1 = 0)) ||
       (decide (v = pairV p) && decide (j.1 = n - 1))) := rfl
theorem cfVertexAdj_pairGad_dom (p : ℕ) (j : Fin (cfPairSize n)) (v : ℕ) :
    cfVertexAdj n c (.pairGad p j) (.dom v) =
      ((decide (v = pairU p) && decide (j.1 = 0)) ||
       (decide (v = pairV p) && decide (j.1 = n - 1))) := rfl
theorem cfVertexAdj_domMark_pairGad (v : ℕ) (i : Fin n) (p : ℕ) (j : Fin (cfPairSize n)) :
    cfVertexAdj n c (.domMark v i) (.pairGad p j) = false := rfl
theorem cfVertexAdj_pairGad_domMark (p : ℕ) (j : Fin (cfPairSize n)) (v : ℕ) (i : Fin n) :
    cfVertexAdj n c (.pairGad p j) (.domMark v i) = false := rfl
theorem cfVertexAdj_pairGad_pairGad (p : ℕ) (i : Fin (cfPairSize n)) (q : ℕ)
    (j : Fin (cfPairSize n)) : cfVertexAdj n c (.pairGad p i) (.pairGad q j) =
      (decide (p = q) && pairLocalAdj n (symEdge c (pairU p) (pairV p)) i.1 j.1) := rfl
theorem mapCFVertex_dom (f : Equiv.Perm ℕ) (v : ℕ) : mapCFVertex n f (.dom v) = .dom (f v) := rfl
theorem mapCFVertex_domMark (f : Equiv.Perm ℕ) (v : ℕ) (i : Fin n) :
    mapCFVertex n f (.domMark v i) = .domMark (f v) i := rfl
theorem mapCFVertex_pairGad (f : Equiv.Perm ℕ) (p : ℕ) (j : Fin (cfPairSize n)) :
    mapCFVertex n f (.pairGad p j) = .pairGad (pairIdx (f (pairU p)) (f (pairV p)))
      (if f (pairU p) < f (pairV p) then j else flipLocal n j) := rfl
theorem mapCFPerm_apply (f : Equiv.Perm ℕ) (u : ℕ) :
    mapCFPerm n hn f u = cfVertexEquiv n hn (mapCFVertex n f ((cfVertexEquiv n hn).symm u)) := rfl
theorem pairMark1Att_eq (p : ℕ) :
    pairMark1Att n hn c p = .pairGad p ⟨if symEdge c (pairU p) (pairV p) then 0 else 1,
      by dsimp [cfPairSize]; split_ifs <;> omega⟩ := rfl
theorem pairMark2Att_eq (p : ℕ) :
    pairMark2Att n hn c p = .pairGad p ⟨if symEdge c (pairU p) (pairV p) then n - 1 else n - 2,
      by dsimp [cfPairSize]; split_ifs <;> omega⟩ := rfl
theorem pairMark3Att_eq (p : ℕ) :
    pairMark3Att n hn c p = .pairGad p ⟨if symEdge c (pairU p) (pairV p) then 1 else 0,
      by dsimp [cfPairSize]; split_ifs <;> omega⟩ := rfl
theorem pairMark4Att_eq (p : ℕ) :
    pairMark4Att n hn c p = .pairGad p ⟨if symEdge c (pairU p) (pairV p) then n - 2 else n - 1,
      by dsimp [cfPairSize]; split_ifs <;> omega⟩ := rfl
theorem pairMark1Emb_eq (p : ℕ) (i : Fin (n + 1)) :
    pairMark1Emb n hn p i = .pairGad p ⟨n + i.1, by dsimp [cfPairSize]; omega⟩ := rfl
theorem pairMark2Emb_eq (p : ℕ) (i : Fin (n + 1)) :
    pairMark2Emb n hn p i = .pairGad p ⟨2 * n + 1 + i.1, by dsimp [cfPairSize]; omega⟩ := rfl
theorem pairMark3Emb_eq (p : ℕ) (i : Fin (n + 2)) :
    pairMark3Emb n hn p i = .pairGad p ⟨3 * n + 2 + i.1, by dsimp [cfPairSize]; omega⟩ := rfl
theorem pairMark4Emb_eq (p : ℕ) (i : Fin (n + 2)) :
    pairMark4Emb n hn p i = .pairGad p ⟨4 * n + 4 + i.1, by dsimp [cfPairSize]; omega⟩ := rfl
end API

end CycleFreeGeometry

end Papers.arxiv_2512_09832
