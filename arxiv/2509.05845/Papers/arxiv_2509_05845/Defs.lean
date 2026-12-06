module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rogelio N. Lopez-Bonilla, Julian Allagan,
   Shawn M. Langley, Angel J. Clinton, "Golden Ratio Growth and Phase Transitions in Chromatic
   Counts of Circular Chord Graphs", arXiv:2509.05845, https://arxiv.org/abs/2509.05845.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticCycles
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic

/-!
# Generalized Circular Chord Graphs and Window Automata

Definitions and foundational API for generalized circular chord graphs $\mathcal{C}_n^{(k)}$ on
`ZMod n`, chromatic counts $P(\mathcal{C}_n^{(k)}, q)$ via `SimpleGraph.chromaticPolynomial`,
vertex-transitivity, degree regularity, parity `2`- and `4`-colorability, and single-window and
paired-window transfer-matrix state spaces and operators.

## Main declarations

- **Generalized circular chord graphs**:
  `Papers.arxiv_2509_05845.localCircularChordGraph`,
  `Papers.arxiv_2509_05845.circularChordGraph`,
  `Papers.arxiv_2509_05845.chromaticCount`,
  `Papers.arxiv_2509_05845.localChromaticCount`,
  `Papers.arxiv_2509_05845.threeColorCount`,
  `Papers.arxiv_2509_05845.circularChordTranslate`,
  `Papers.arxiv_2509_05845.exists_iso_circularChordGraph_apply_eq`,
  `Papers.arxiv_2509_05845.isRegularOfDegree_circularChordGraph_of_odd`,
  `Papers.arxiv_2509_05845.isRegularOfDegree_circularChordGraph_of_even`,
  `Papers.arxiv_2509_05845.circularChordGraph_colorable_two_of_mod_four`,
  `Papers.arxiv_2509_05845.chromaticNumber_circularChordGraph_eq_two_of_mod_four`,
  `Papers.arxiv_2509_05845.not_colorable_two_circularChordGraph_of_odd`,
  `Papers.arxiv_2509_05845.not_colorable_two_circularChordGraph_of_four_dvd`,
  `Papers.arxiv_2509_05845.circularChordGraph_three_colorable_four`.
- **Single-window and paired-window automata**:
  `Papers.arxiv_2509_05845.LegalWindow`, `Papers.arxiv_2509_05845.singleWindowStep`,
  `Papers.arxiv_2509_05845.singleWindowMatrix`, `Papers.arxiv_2509_05845.PairedWindow`,
  `Papers.arxiv_2509_05845.pairedWindowStep`, `Papers.arxiv_2509_05845.pairedShiftMatrix`,
  `Papers.arxiv_2509_05845.pairedSwap`, `Papers.arxiv_2509_05845.pairedSwapMatrix`,
  `Papers.arxiv_2509_05845.pairedSwapMatrix_mul_self`,
  `Papers.arxiv_2509_05845.pairedSwapMatrix_comm_pairedShiftMatrix`.

## Source correspondence

Corresponds to `arXiv:2509.05845v1`:
- Section 1 (Definition 1.1, lines 72, 79–88): `localCircularChordGraph`, `circularChordGraph`,
  `chromaticCount`, `threeColorCount`, `circularChordTranslate`,
  `exists_iso_circularChordGraph_apply_eq`.
- Section 3 (lines 125–135, 210–223): `LegalWindow`, `singleWindowStep`, `singleWindowMatrix`,
  `PairedWindow`, `pairedWindowStep`, `pairedShiftMatrix`, `pairedSwap`, `pairedSwapMatrix`.

## Formalization Notes

None in this module (see `TransferMatrix.lean` and `BoundsAndTable.lean` for transfer-matrix and
small-graph discrepancies).
-/

public section

namespace Papers.arxiv_2509_05845

open SimpleGraph Polynomial

/-! ### Generalized Circular Chord Graphs -/

section CircularChordGraph

/-- The diameter-free circular chord graph on `ZMod n` with cycle steps `±1` and chord steps
`±k`. -/
def localCircularChordGraph (n k : ℕ) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ (v = u + 1 ∨ u = v + 1 ∨ v = u + (k : ZMod n) ∨ u = v + (k : ZMod n))
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Defining relation for `localCircularChordGraph` via `SimpleGraph.fromRel`. -/
theorem localCircularChordGraph_def (n k : ℕ) :
    localCircularChordGraph n k =
      fromRel (fun u v : ZMod n ↦ v = u + 1 ∨ v = u + (k : ZMod n)) := by
  ext u v; simp only [localCircularChordGraph, fromRel_adj]; tauto

@[simp, grind =]
theorem localCircularChordGraph_adj (n k : ℕ) (u v : ZMod n) :
    (localCircularChordGraph n k).Adj u v ↔
      u ≠ v ∧ (v = u + 1 ∨ u = v + 1 ∨ v = u + (k : ZMod n) ∨ u = v + (k : ZMod n)) := by rfl

/-- Computable decidability of adjacency in `localCircularChordGraph n k`. -/
instance instDecidableRelLocalCircularChordGraphAdj (n k : ℕ) :
    DecidableRel (localCircularChordGraph n k).Adj := fun u v ↦
  decidable_of_iff _ (localCircularChordGraph_adj n k u v).symm

/-- `localCircularChordGraph n k` is the circulant graph on `ZMod n` with jump set `{1, k}`. -/
theorem localCircularChordGraph_eq_circulantGraph (n k : ℕ) :
    localCircularChordGraph n k = circulantGraph {(1 : ZMod n), (k : ZMod n)} := by
  ext u v
  simp only [localCircularChordGraph_adj, circulantGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  grind

/-- The generalized circular chord graph $\mathcal{C}_n^{(k)}$ on `ZMod n`, combining cycle
edges `±1`, chord edges `±k`, and, for even `n`, diameter edges `±(n / 2)`. -/
def circularChordGraph (n k : ℕ) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧
    (v = u + 1 ∨ u = v + 1 ∨ v = u + (k : ZMod n) ∨ u = v + (k : ZMod n) ∨
      (Even n ∧ (v = u + ((n / 2 : ℕ) : ZMod n) ∨ u = v + ((n / 2 : ℕ) : ZMod n))))
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Defining decomposition of `circularChordGraph n k` in terms of `localCircularChordGraph` and
diameter edges when `n` is even. -/
theorem circularChordGraph_def (n k : ℕ) :
    circularChordGraph n k =
      if Even n then localCircularChordGraph n k ⊔ circulantGraph {((n / 2 : ℕ) : ZMod n)}
      else localCircularChordGraph n k := by
  split_ifs with hn
  · ext u v
    simp only [circularChordGraph, sup_adj, localCircularChordGraph_adj, circulantGraph_adj,
      Set.mem_singleton_iff, hn, true_and]
    grind
  · ext u v; simp only [circularChordGraph, localCircularChordGraph_adj, hn, false_and, or_false]

@[simp, grind =]
theorem circularChordGraph_adj (n k : ℕ) (u v : ZMod n) :
    (circularChordGraph n k).Adj u v ↔
      u ≠ v ∧ (v = u + 1 ∨ u = v + 1 ∨ v = u + (k : ZMod n) ∨ u = v + (k : ZMod n) ∨
        (Even n ∧ (v = u + ((n / 2 : ℕ) : ZMod n) ∨ u = v + ((n / 2 : ℕ) : ZMod n)))) := by rfl

/-- Computable decidability of adjacency in `circularChordGraph n k`. -/
instance instDecidableRelCircularChordGraphAdj (n k : ℕ) :
    DecidableRel (circularChordGraph n k).Adj := fun u v ↦
  decidable_of_iff _ (circularChordGraph_adj n k u v).symm

/-- The chromatic count $P(\mathcal{C}_n^{(k)}, q)$ for `n > 0` (`[NeZero n]`) evaluated via
`SimpleGraph.chromaticPolynomial` (and `0` at the degenerate modulus `n = 0`). -/
noncomputable def chromaticCount (n k q : ℕ) : ℤ :=
  if h : n = 0 then 0
  else
    let _ : NeZero n := ⟨h⟩
    (circularChordGraph n k).chromaticPolynomial.eval (q : ℤ)

/-- Unfolding lemma for `chromaticCount` when `[NeZero n]`. -/
theorem chromaticCount_def {n : ℕ} [NeZero n] (k q : ℕ) :
    chromaticCount n k q = (circularChordGraph n k).chromaticPolynomial.eval (q : ℤ) := by
  simp only [chromaticCount, NeZero.ne n, ↓reduceDIte]

@[simp]
theorem chromaticCount_eq_natCard {n : ℕ} [NeZero n] (k q : ℕ) :
    chromaticCount n k q = (Nat.card ((circularChordGraph n k).Coloring (Fin q)) : ℤ) := by
  rw [chromaticCount_def, eval_chromaticPolynomial_natCast_eq_natCard]

/-- The local (diameter-free) chromatic count $P(\mathcal{C}_{n,\mathrm{local}}^{(k)}, q)$ for
`n > 0` (`[NeZero n]`), and `0` at the degenerate modulus `n = 0`. -/
noncomputable def localChromaticCount (n k q : ℕ) : ℤ :=
  if h : n = 0 then 0
  else
    let _ : NeZero n := ⟨h⟩
    (localCircularChordGraph n k).chromaticPolynomial.eval (q : ℤ)

/-- Unfolding lemma for `localChromaticCount` when `[NeZero n]`. -/
theorem localChromaticCount_def {n : ℕ} [NeZero n] (k q : ℕ) :
    localChromaticCount n k q =
      (localCircularChordGraph n k).chromaticPolynomial.eval (q : ℤ) := by
  simp only [localChromaticCount, NeZero.ne n, ↓reduceDIte]

@[simp]
theorem localChromaticCount_eq_natCard {n : ℕ} [NeZero n] (k q : ℕ) :
    localChromaticCount n k q =
      (Nat.card ((localCircularChordGraph n k).Coloring (Fin q)) : ℤ) := by
  rw [localChromaticCount_def, eval_chromaticPolynomial_natCast_eq_natCard]

/-- The `3`-coloring sequence $a(n) := P(\mathcal{C}_n^{(3)}, 3)$. -/
noncomputable def threeColorCount (n : ℕ) : ℤ :=
  chromaticCount n 3 3

/-- Unfolding lemma for `threeColorCount` when `[NeZero n]`. -/
theorem threeColorCount_def {n : ℕ} [NeZero n] :
    threeColorCount n = (circularChordGraph n 3).chromaticPolynomial.eval 3 := by
  exact chromaticCount_def 3 3

@[simp]
theorem threeColorCount_eq_chromaticCount (n : ℕ) :
    threeColorCount n = chromaticCount n 3 3 := by rfl

/-- Every edge of `localCircularChordGraph n k` is an edge of `circularChordGraph n k`. -/
theorem localCircularChordGraph_le_circularChordGraph (n k : ℕ) :
    localCircularChordGraph n k ≤ circularChordGraph n k := by
  rintro u v ⟨hne, h⟩; exact ⟨hne, by tauto⟩

/-- For odd `n`, `circularChordGraph n k` has no diameter edges and equals
`localCircularChordGraph n k`. -/
@[simp]
theorem circularChordGraph_eq_local_of_odd {n k : ℕ} (hn : Odd n) :
    circularChordGraph n k = localCircularChordGraph n k := by
  rw [circularChordGraph_def, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

/-- For odd `n`, `chromaticCount n k q = localChromaticCount n k q`. -/
theorem chromaticCount_eq_local_of_odd {n k q : ℕ} (hn : Odd n) :
    chromaticCount n k q = localChromaticCount n k q := by
  have : NeZero n := ⟨by rintro rfl; exact (by decide : ¬ Odd 0) hn⟩
  rw [chromaticCount_def, localChromaticCount_def, circularChordGraph_eq_local_of_odd hn]

/-- At `n = 6` and `k = 3`, the diameter offset `n / 2 = 3` coincides with the chord offset, so
`circularChordGraph 6 3 = localCircularChordGraph 6 3`. -/
@[simp]
theorem circularChordGraph_six_three_eq_local :
    circularChordGraph 6 3 = localCircularChordGraph 6 3 := by
  ext u v; have h3 : ((6 / 2 : ℕ) : ZMod 6) = (3 : ZMod 6) := rfl
  simp only [circularChordGraph_adj, localCircularChordGraph_adj, h3]; tauto

/-- `circularChordGraph n k` is a circulant graph on `ZMod n` with jump set `{1, k}` for odd `n`
and `{1, k, n / 2}` for even `n`. -/
theorem circularChordGraph_eq_circulantGraph (n k : ℕ) :
    circularChordGraph n k =
      if Even n then circulantGraph {(1 : ZMod n), (k : ZMod n), ((n / 2 : ℕ) : ZMod n)}
      else circulantGraph {(1 : ZMod n), (k : ZMod n)} := by
  split_ifs with hn
  · ext u v
    simp only [circularChordGraph_adj, circulantGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, hn, true_and]
    grind
  · rw [circularChordGraph_eq_local_of_odd (Nat.not_even_iff_odd.mp hn),
      localCircularChordGraph_eq_circulantGraph]

/-- Translation `v ↦ v + a` as an automorphism of `circularChordGraph n k`. -/
def circularChordTranslate (n k : ℕ) (a : ZMod n) :
    circularChordGraph n k ≃g circularChordGraph n k where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro u v
    change (circularChordGraph n k).Adj (u + a) (v + a) ↔ (circularChordGraph n k).Adj u v
    simp only [circularChordGraph_adj]; grind

@[simp]
theorem circularChordTranslate_apply (n k : ℕ) (a v : ZMod n) :
    circularChordTranslate n k a v = v + a := by rfl

@[simp]
theorem circularChordTranslate_symm_apply (n k : ℕ) (a v : ZMod n) :
    (circularChordTranslate n k a).symm v = v - a := by
  change (Equiv.addRight a).symm v = v - a; simp [sub_eq_add_neg]

/-- `circularChordGraph n k` is vertex-transitive: every pair of vertices is connected by a graph
automorphism. -/
theorem exists_iso_circularChordGraph_apply_eq (n k : ℕ) (u v : ZMod n) :
    ∃ f : circularChordGraph n k ≃g circularChordGraph n k, f u = v :=
  ⟨circularChordTranslate n k (v - u), by simp⟩

private lemma natCast_zmod_ne_zero {n a : ℕ} (ha : 0 < a) (han : a < n) : (a : ZMod n) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff a n).not.mpr (Nat.not_dvd_of_pos_of_lt ha han)

private lemma zmod_natCast_ne {n a b : ℕ} (hab : a < b) (hbn : b < n) :
    (a : ZMod n) ≠ (b : ZMod n) := fun h ↦
  natCast_zmod_ne_zero (show 0 < b - a by omega) (show b - a < n by omega)
    (by rw [Nat.cast_sub hab.le, h, sub_self])

private lemma zmod_natCast_ne_neg {n a b : ℕ} (ha : 0 < a + b) (hab : a + b < n) :
    (a : ZMod n) ≠ -(b : ZMod n) := fun h ↦
  natCast_zmod_ne_zero ha hab (by rw [Nat.cast_add, h, neg_add_cancel])

private lemma zmod_ne_add {n : ℕ} (v : ZMod n) {a : ZMod n} (ha : a ≠ 0) : v ≠ v + a :=
  fun h ↦ ha (add_left_cancel (a := v) (by rw [add_zero]; exact h.symm))

private lemma zmod_four_offsets_distinct {n k : ℕ} (hk : 1 < k) (hkn : 2 * k < n) :
    (1 : ZMod n) ≠ 0 ∧ (-1 : ZMod n) ≠ 0 ∧ (k : ZMod n) ≠ 0 ∧ (-(k : ZMod n)) ≠ 0 ∧
      (1 : ZMod n) ≠ -1 ∧ (1 : ZMod n) ≠ k ∧ (1 : ZMod n) ≠ -(k : ZMod n) ∧
      (-1 : ZMod n) ≠ k ∧ (-1 : ZMod n) ≠ -(k : ZMod n) ∧ (k : ZMod n) ≠ -(k : ZMod n) := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (n := n) (a := 1) (by omega) (by omega)
  have hk0 : (k : ZMod n) ≠ 0 := natCast_zmod_ne_zero (by omega) (by omega)
  have h1k : (1 : ZMod n) ≠ k := by simpa using zmod_natCast_ne (n := n) (a := 1) hk (by omega)
  have h1mk : (1 : ZMod n) ≠ -(k : ZMod n) := by
    simpa using zmod_natCast_ne_neg (n := n) (a := 1) (b := k) (by omega) (by omega)
  exact ⟨h1, neg_ne_zero.mpr h1, hk0, neg_ne_zero.mpr hk0,
    by simpa using zmod_natCast_ne_neg (n := n) (a := 1) (b := 1) (by omega) (by omega), h1k, h1mk,
    fun h ↦ h1mk (by rw [← h, neg_neg]), fun h ↦ h1k (neg_injective h),
    zmod_natCast_ne_neg (n := n) (a := k) (b := k) (by omega) (by omega)⟩

/-- Explicit neighbor finset of a vertex in `circularChordGraph n k` when `n` is odd, `1 < k`,
and `2 * k < n`. -/
theorem neighborFinset_circularChordGraph_of_odd {n k : ℕ} [NeZero n]
    (hn : Odd n) (hk : 1 < k) (hkn : 2 * k < n) (v : ZMod n) :
    (circularChordGraph n k).neighborFinset v =
      {v + 1, v - 1, v + (k : ZMod n), v - (k : ZMod n)} := by
  have ⟨h10, hm10, hk0, hmk0, _⟩ := zmod_four_offsets_distinct hk hkn
  ext w; simp only [mem_neighborFinset, circularChordGraph_adj, Nat.not_even_iff_odd.mpr hn,
    false_and, or_false, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (eq_sub_of_add_eq h.symm))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (eq_sub_of_add_eq h.symm)))
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨zmod_ne_add v h10, Or.inl rfl⟩
    · exact ⟨by simpa [sub_eq_add_neg] using zmod_ne_add v hm10, Or.inr (Or.inl (by ring))⟩
    · exact ⟨zmod_ne_add v hk0, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by simpa [sub_eq_add_neg] using zmod_ne_add v hmk0,
        Or.inr (Or.inr (Or.inr (by ring)))⟩

/-- When `n` is odd, `1 < k`, and `2 * k < n`, `circularChordGraph n k` is `4`-regular. -/
theorem isRegularOfDegree_circularChordGraph_of_odd {n k : ℕ} [NeZero n]
    (hn : Odd n) (hk : 1 < k) (hkn : 2 * k < n) :
    (circularChordGraph n k).IsRegularOfDegree 4 := fun v ↦ by
  have ⟨_, _, _, _, h1m1, h1k, h1mk, hm1k, hm1mk, hkmk⟩ := zmod_four_offsets_distinct hk hkn
  rw [← card_neighborFinset_eq_degree, neighborFinset_circularChordGraph_of_odd hn hk hkn v]
  simp only [sub_eq_add_neg]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [h1m1, h1k, h1mk, hm1k, hm1mk, hkmk]

/-- Explicit neighbor finset of a vertex in `circularChordGraph n k` when `n` is even, `1 < k`,
and `2 * k < n`. -/
theorem neighborFinset_circularChordGraph_of_even {n k : ℕ} [NeZero n]
    (hn : Even n) (hk : 1 < k) (hkn : 2 * k < n) (v : ZMod n) :
    (circularChordGraph n k).neighborFinset v =
      {v + 1, v - 1, v + (k : ZMod n), v - (k : ZMod n), v + ((n / 2 : ℕ) : ZMod n)} := by
  have ⟨h10, hm10, hk0, hmk0, _⟩ := zmod_four_offsets_distinct hk hkn
  have hm : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  have hm0 : ((n / 2 : ℕ) : ZMod n) ≠ 0 := natCast_zmod_ne_zero (by omega) (by omega)
  have h2half : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]
  ext w; simp only [mem_neighborFinset, circularChordGraph_adj, hn, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (eq_sub_of_add_eq h.symm))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq h.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by
        calc w = (w + ((n / 2 : ℕ) : ZMod n)) + ((n / 2 : ℕ) : ZMod n) := by
              rw [add_assoc, h2half, add_zero]
          _ = v + ((n / 2 : ℕ) : ZMod n) := by rw [← h]))))
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨zmod_ne_add v h10, Or.inl rfl⟩
    · exact ⟨by simpa [sub_eq_add_neg] using zmod_ne_add v hm10, Or.inr (Or.inl (by ring))⟩
    · exact ⟨zmod_ne_add v hk0, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by simpa [sub_eq_add_neg] using zmod_ne_add v hmk0,
        Or.inr (Or.inr (Or.inr (Or.inl (by ring))))⟩
    · exact ⟨zmod_ne_add v hm0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

/-- When `n` is even, `1 < k`, and `2 * k < n`, `circularChordGraph n k` is `5`-regular. -/
theorem isRegularOfDegree_circularChordGraph_of_even {n k : ℕ} [NeZero n]
    (hn : Even n) (hk : 1 < k) (hkn : 2 * k < n) :
    (circularChordGraph n k).IsRegularOfDegree 5 := fun v ↦ by
  have ⟨_, _, _, _, h1m1, h1k, h1mk, hm1k, hm1mk, hkmk⟩ := zmod_four_offsets_distinct hk hkn
  have hm : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  have hm1 : (1 : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) := by
    simpa using zmod_natCast_ne (n := n) (a := 1) (b := n / 2) (by omega) (by omega)
  have hmm1 : (-1 : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) := by
    have h := zmod_natCast_ne_neg (n := n) (a := n / 2) (b := 1) (by omega) (by omega)
    simp only [Nat.cast_one] at h; exact h.symm
  have hmk : (k : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) := zmod_natCast_ne (by omega) (by omega)
  have hmmk : (-(k : ZMod n)) ≠ ((n / 2 : ℕ) : ZMod n) :=
    (zmod_natCast_ne_neg (n := n) (a := n / 2) (b := k) (by omega) (by omega)).symm
  rw [← card_neighborFinset_eq_degree, neighborFinset_circularChordGraph_of_even hn hk hkn v]
  simp only [sub_eq_add_neg]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [h1m1, h1k, h1mk, hm1k, hm1mk, hkmk, hm1, hmm1, hmk, hmmk]

private lemma zmod_add_natCast_val {n : ℕ} [NeZero n] (u : ZMod n) (a : ℕ) :
    (u + (a : ZMod n)).val = (u.val + a) % n := by
  calc (u + (a : ZMod n)).val = (((u.val + a : ℕ) : ZMod n)).val := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
    _ = (u.val + a) % n := ZMod.val_natCast n (u.val + a)

/-- When `n ≡ 2 [MOD 4]` and `k` is odd, `circularChordGraph n k` is bipartite (`2`-colorable)
via vertex-index parity `v ↦ v.val % 2`. -/
theorem circularChordGraph_colorable_two_of_mod_four {n k : ℕ}
    (hn : n ≡ 2 [MOD 4]) (hk : Odd k) : (circularChordGraph n k).Colorable 2 := by
  have hmod : n % 4 = 2 := by simpa [Nat.ModEq] using hn
  have hne : NeZero n := ⟨by omega⟩
  have h2 : 2 ∣ n := ⟨n / 2, by omega⟩
  have hhalf : Odd (n / 2) := by rw [Nat.odd_iff]; omega
  refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} huv hcol ↦ ?_⟩
  have hmod_eq : u.val % 2 = v.val % 2 := congrArg Fin.val hcol
  have hstep : ∀ (x y : ZMod n) (a : ℕ), Odd a → y = x + (a : ZMod n) → x.val % 2 ≠ y.val % 2 :=
    fun x y a ha hy ↦ by
      rw [hy, zmod_add_natCast_val, Nat.mod_mod_of_dvd _ h2]; have := Nat.odd_iff.mp ha; omega
  rcases (circularChordGraph_adj n k u v).mp huv with ⟨_, h | h | h | h | ⟨_, h | h⟩⟩
  · exact hstep u v 1 odd_one (by simpa using h) hmod_eq
  · exact hstep v u 1 odd_one (by simpa using h) hmod_eq.symm
  · exact hstep u v k hk h hmod_eq
  · exact hstep v u k hk h hmod_eq.symm
  · exact hstep u v (n / 2) hhalf h hmod_eq
  · exact hstep v u (n / 2) hhalf h hmod_eq.symm

/-- When `n ≡ 2 [MOD 4]` (`n ≥ 2`) and `k` is odd, `circularChordGraph n k` has chromatic
number `2`. -/
theorem chromaticNumber_circularChordGraph_eq_two_of_mod_four {n k : ℕ}
    (hn : n ≡ 2 [MOD 4]) (hk : Odd k) :
    (circularChordGraph n k).chromaticNumber = 2 := by
  have hmod : n % 4 = 2 := by simpa [Nat.ModEq] using hn
  have hne : NeZero n := ⟨by omega⟩
  refine le_antisymm (circularChordGraph_colorable_two_of_mod_four hn hk).chromaticNumber_le ?_
  refine two_le_chromaticNumber_of_adj (u := (0 : ZMod n)) (v := (1 : ZMod n)) ?_
  rw [circularChordGraph_adj]
  refine ⟨?_, Or.inl (by ring)⟩
  simpa using (natCast_zmod_ne_zero (n := n) (a := 1) (by omega) (by omega)).symm

/-- When `n ≡ 2 [MOD 4]` and `k` is odd, `circularChordGraph n k` is `3`-colorable. -/
theorem circularChordGraph_colorable_three_of_mod_four {n k : ℕ}
    (hn : n ≡ 2 [MOD 4]) (hk : Odd k) : (circularChordGraph n k).Colorable 3 :=
  (circularChordGraph_colorable_two_of_mod_four hn hk).mono (by omega)

private lemma coloring_two_parity_along_cycle {n k : ℕ} (hn : 2 ≤ n)
    (C : (circularChordGraph n k).Coloring (Fin 2)) (m : ℕ) :
    (C (m : ZMod n)).val = ((C 0).val + m) % 2 := by
  have hne : NeZero n := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (n := n) (a := 1) (by omega) (by omega)
  induction m with
  | zero => simp [Nat.mod_eq_of_lt (C 0).isLt]
  | succ m ih =>
    have hadj : (circularChordGraph n k).Adj (m : ZMod n) ((m + 1 : ℕ) : ZMod n) := by
      rw [circularChordGraph_adj]
      refine ⟨?_, Or.inl (by push_cast; ring)⟩
      simpa [Nat.cast_add, Nat.cast_one] using zmod_ne_add (m : ZMod n) h10
    have hne_col : (C (m : ZMod n)).val ≠ (C ((m + 1 : ℕ) : ZMod n)).val := fun hEq ↦
      C.valid hadj (Fin.ext hEq)
    have hlt0 := (C (m : ZMod n)).isLt
    have hlt1 := (C ((m + 1 : ℕ) : ZMod n)).isLt
    omega

/-- For odd `n ≥ 3`, `circularChordGraph n k` contains an odd cycle and is not `2`-colorable. -/
theorem not_colorable_two_circularChordGraph_of_odd {n k : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) :
    ¬ (circularChordGraph n k).Colorable 2 := by
  rintro ⟨C⟩
  have h := coloring_two_parity_along_cycle (by omega) C n
  rw [ZMod.natCast_self] at h
  have := Nat.odd_iff.mp hn
  have := (C 0).isLt
  omega

/-- For `4 ∣ n` with `n ≥ 4`, `circularChordGraph n k` contains the odd cycle
`0 - 1 - ⋯ - (n / 2) - 0` and is not `2`-colorable. -/
theorem not_colorable_two_circularChordGraph_of_four_dvd {n k : ℕ} (hn4 : 4 ≤ n) (h4 : 4 ∣ n) :
    ¬ (circularChordGraph n k).Colorable 2 := by
  rintro ⟨C⟩
  have hne : NeZero n := ⟨by omega⟩
  set m := n / 2
  have hm_even : m % 2 = 0 := by omega
  have h := coloring_two_parity_along_cycle (by omega) C m
  have hadj : (circularChordGraph n k).Adj 0 (m : ZMod n) := by
    rw [circularChordGraph_adj]
    refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨m, by omega⟩, Or.inl (by simp [m])⟩)))⟩
    exact (natCast_zmod_ne_zero (n := n) (a := m) (by omega) (by omega)).symm
  have hne_col : (C 0).val ≠ (C (m : ZMod n)).val := fun hEq ↦ C.valid hadj (Fin.ext hEq)
  have := (C 0).isLt
  omega

/-- For all `n ≥ 6`, `localCircularChordGraph n 3` is `4`-colorable. -/
theorem localCircularChordGraph_three_colorable_four {n : ℕ} (hn : 6 ≤ n) :
    (localCircularChordGraph n 3).Colorable 4 := by
  have hne : NeZero n := ⟨by omega⟩
  let colNat : ℕ → ℕ := fun x ↦
    if x = n - 3 then 2 else if x = n - 2 then 3 else if x = n - 1 then 2 else x % 2
  have hstep : ∀ (u v : ZMod n) (d : ℕ), (d = 1 ∨ d = 3) → v = u + (d : ZMod n) →
      colNat u.val ≠ colNat v.val := by
    intro u v d hd hv hcol; have hu_lt : u.val < n := ZMod.val_lt u
    have hv_val : v.val = if u.val + d < n then u.val + d else u.val + d - n := by
      rw [hv, zmod_add_natCast_val]; split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by rcases hd with rfl | rfl <;> omega)]
    dsimp only [colNat] at hcol; rw [hv_val] at hcol
    split_ifs at hcol <;> rcases hd with rfl | rfl <;> omega
  refine ⟨Coloring.mk (fun v ↦ ⟨colNat v.val, by dsimp only [colNat]; split_ifs <;> omega⟩)
    fun {u v} huv hcol ↦ ?_⟩
  have hval : colNat u.val = colNat v.val := congrArg Fin.val hcol
  rcases (localCircularChordGraph_adj n 3 u v).mp huv with ⟨_, h | h | h | h⟩
  · exact hstep u v 1 (Or.inl rfl) (by simpa using h) hval
  · exact hstep v u 1 (Or.inl rfl) (by simpa using h) hval.symm
  · exact hstep u v 3 (Or.inr rfl) h hval
  · exact hstep v u 3 (Or.inr rfl) h hval.symm

private lemma circularChordGraph_three_colorable_four_of_four_dvd {n : ℕ}
    (hn : 6 ≤ n) (h4 : n % 4 = 0) : (circularChordGraph n 3).Colorable 4 := by
  have hne : NeZero n := ⟨by omega⟩
  set m := n / 2; have hm2 : 2 * m = n := by omega
  have h2 : 2 ∣ n := ⟨m, hm2.symm⟩
  refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2 + 2 * ((v.val / m) % 2), by omega⟩)
    fun {u v} huv hcol ↦ ?_⟩
  have hval := congrArg Fin.val hcol; dsimp only at hval
  have hmod2 : u.val % 2 = v.val % 2 := by omega
  have hdiv : (u.val / m) % 2 = (v.val / m) % 2 := by omega
  have hpar : ∀ (x y : ZMod n) (a : ℕ), Odd a → y = x + (a : ZMod n) → x.val % 2 ≠ y.val % 2 :=
    fun x y a ha hy ↦ by
      rw [hy, zmod_add_natCast_val, Nat.mod_mod_of_dvd _ h2]; have := Nat.odd_iff.mp ha; omega
  have hdiam : ∀ (x y : ZMod n), y = x + (m : ZMod n) → (x.val / m) % 2 ≠ (y.val / m) % 2 :=
    fun x y hy ↦ by
      have hy_val : y.val = (x.val + m) % n := by rw [hy, zmod_add_natCast_val]
      have hx_lt : x.val < 2 * m := hm2.symm ▸ ZMod.val_lt x
      by_cases hxm : x.val < m
      · have hy_eq : y.val = x.val + m := by rw [hy_val, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.div_eq_of_lt hxm, hy_eq, Nat.add_div_right _ (by omega),
          Nat.div_eq_of_lt hxm]; omega
      · have hy_eq : y.val = x.val - m := by
          rw [hy_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [show x.val / m = 1 by rw [show x.val = (x.val - m) + m by omega,
          Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)],
          Nat.div_eq_of_lt (by rw [hy_eq]; omega)]; omega
  rcases (circularChordGraph_adj n 3 u v).mp huv with ⟨_, h | h | h | h | ⟨_, h | h⟩⟩
  · exact hpar u v 1 odd_one (by simpa using h) hmod2
  · exact hpar v u 1 odd_one (by simpa using h) hmod2.symm
  · exact hpar u v 3 (by decide) h hmod2
  · exact hpar v u 3 (by decide) h hmod2.symm
  · exact hdiam u v h hdiv
  · exact hdiam v u h hdiv.symm

/-- For every `n ≥ 6`, `circularChordGraph n 3` is `4`-colorable. -/
theorem circularChordGraph_three_colorable_four {n : ℕ} (hn : 6 ≤ n) :
    (circularChordGraph n 3).Colorable 4 := by
  by_cases hodd : Odd n
  · rw [circularChordGraph_eq_local_of_odd hodd]
    exact localCircularChordGraph_three_colorable_four hn
  · have hn2 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
    by_cases hn4 : n % 4 = 0
    · exact circularChordGraph_three_colorable_four_of_four_dvd hn hn4
    · exact (circularChordGraph_colorable_two_of_mod_four
        (by rw [Nat.ModEq]; omega) (by decide)).mono (by omega)

end CircularChordGraph

/-! ### Single-Window and Paired-Window State Spaces and Operators -/

section WindowAutomata

/-- A legal length-`k` color window over `Fin q`: consecutive positions must differ. -/
@[ext]
structure LegalWindow (k q : ℕ) : Type where
  /-- The color assigned to each window position. -/
  toFun : Fin k → Fin q
  /-- Consecutive positions in the window have distinct colors. -/
  adj_ne : ∀ i : Fin k, ∀ h : i.val + 1 < k, toFun ⟨i.val + 1, h⟩ ≠ toFun i

/-- Function coercion evaluating a legal window at an index `Fin k`. -/
instance instCoeFunLegalWindow (k q : ℕ) : CoeFun (LegalWindow k q) (fun _ ↦ Fin k → Fin q) :=
  ⟨LegalWindow.toFun⟩

@[simp]
theorem LegalWindow.coe_mk {k q : ℕ} (toFun : Fin k → Fin q)
    (adj_ne : ∀ i : Fin k, ∀ h : i.val + 1 < k, toFun ⟨i.val + 1, h⟩ ≠ toFun i) :
    ⇑(LegalWindow.mk toFun adj_ne) = toFun := by rfl

/-- Equivalence between `LegalWindow k q` and its underlying subtype of `Fin k → Fin q`. -/
def LegalWindow.equivSubtype (k q : ℕ) :
    LegalWindow k q ≃
      {w : Fin k → Fin q // ∀ i : Fin k, ∀ h : i.val + 1 < k, w ⟨i.val + 1, h⟩ ≠ w i} :=
  ⟨fun w ↦ ⟨w.toFun, w.adj_ne⟩, fun w ↦ ⟨w.1, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem LegalWindow.equivSubtype_apply (k q : ℕ) (w : LegalWindow k q) :
    (LegalWindow.equivSubtype k q w).1 = w := by rfl

@[simp]
theorem LegalWindow.equivSubtype_symm_apply (k q : ℕ)
    (w : {w : Fin k → Fin q // ∀ i : Fin k, ∀ h : i.val + 1 < k, w ⟨i.val + 1, h⟩ ≠ w i}) :
    ⇑((LegalWindow.equivSubtype k q).symm w) = w.1 := by rfl

/-- Computable decidable equality on `LegalWindow k q`. -/
instance instDecidableEqLegalWindow (k q : ℕ) : DecidableEq (LegalWindow k q) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.toFun = w₂.toFun)
    ⟨fun h ↦ LegalWindow.ext h, fun h ↦ congrArg LegalWindow.toFun h⟩

/-- Finite enumeration instance on `LegalWindow k q`. -/
instance instFintypeLegalWindow (k q : ℕ) : Fintype (LegalWindow k q) :=
  Fintype.ofEquiv _ (LegalWindow.equivSubtype k q).symm

/-- Single-window shift transition `w → w'`: `w'` shifts `w` left by one position and chooses a
new last entry distinct from `w ⟨0, _⟩` and `w ⟨k - 1, _⟩`. -/
def singleWindowStep {k q : ℕ} (w w' : LegalWindow k q) : Prop :=
  (∀ i : Fin (k - 1), w' ⟨i.val, by omega⟩ = w ⟨i.val + 1, by omega⟩) ∧
    (∀ hk : 0 < k, w' ⟨k - 1, by omega⟩ ≠ w ⟨0, hk⟩ ∧ w' ⟨k - 1, by omega⟩ ≠ w ⟨k - 1, by omega⟩)

/-- Defining formula for `singleWindowStep`. -/
theorem singleWindowStep_def {k q : ℕ} (w w' : LegalWindow k q) :
    singleWindowStep w w' ↔
      (∀ i : Fin (k - 1), w' ⟨i.val, by omega⟩ = w ⟨i.val + 1, by omega⟩) ∧
        (∀ hk : 0 < k,
          w' ⟨k - 1, by omega⟩ ≠ w ⟨0, hk⟩ ∧ w' ⟨k - 1, by omega⟩ ≠ w ⟨k - 1, by omega⟩) := by rfl

/-- Computable decidability of `singleWindowStep`. -/
instance instDecidableRelSingleWindowStep (k q : ℕ) :
    DecidableRel (singleWindowStep (k := k) (q := q)) :=
  fun w w' ↦ decidable_of_iff _ (singleWindowStep_def w w').symm

@[simp, grind =]
theorem singleWindowStep_iff {k q : ℕ} (hk : 2 ≤ k) (w w' : LegalWindow k q) :
    singleWindowStep w w' ↔
      (∀ i : Fin (k - 1), w' ⟨i.val, by omega⟩ = w ⟨i.val + 1, by omega⟩) ∧
        w' ⟨k - 1, by omega⟩ ≠ w ⟨0, by omega⟩ := by
  refine ⟨fun h ↦ ⟨h.1, (h.2 (by omega)).1⟩, fun h ↦ ⟨h.1, fun _ ↦ ⟨h.2, ?_⟩⟩⟩
  have hshift : w' ⟨k - 2, by omega⟩ = w ⟨k - 2 + 1, by omega⟩ := h.1 ⟨k - 2, by omega⟩
  have hne := w'.adj_ne ⟨k - 2, by omega⟩ (show k - 2 + 1 < k by omega)
  have heq : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext (show k - 2 + 1 = k - 1 by omega)
  rw [heq] at hshift hne; exact hshift ▸ hne

/-- The single-window transfer matrix $A_{k,q}$ indexed by `LegalWindow k q`. -/
def singleWindowMatrix (k q : ℕ) : Matrix (LegalWindow k q) (LegalWindow k q) ℤ :=
  Matrix.of fun w w' ↦ if singleWindowStep w w' then 1 else 0

/-- Defining formula for `singleWindowMatrix`. -/
theorem singleWindowMatrix_def (k q : ℕ) :
    singleWindowMatrix k q =
      Matrix.of fun w w' : LegalWindow k q ↦ if singleWindowStep w w' then 1 else 0 := by rfl

@[simp]
theorem singleWindowMatrix_apply (k q : ℕ) (w w' : LegalWindow k q) :
    singleWindowMatrix k q w w' = if singleWindowStep w w' then 1 else 0 := by rfl

/-- A compatible pair of legal length-`k` windows at diametrically opposite positions. -/
@[ext]
structure PairedWindow (k q : ℕ) : Type where
  /-- First (base) window of length `k`. -/
  fst : LegalWindow k q
  /-- Second (diametrically opposite) window of length `k`. -/
  snd : LegalWindow k q
  /-- Diametrically opposite positions receive distinct colors. -/
  compat : ∀ j : Fin k, fst j ≠ snd j

/-- Equivalence between `PairedWindow k q` and the corresponding subtype of
`LegalWindow k q × LegalWindow k q`. -/
def PairedWindow.equivSubtype (k q : ℕ) :
    PairedWindow k q ≃
      {p : LegalWindow k q × LegalWindow k q // ∀ j : Fin k, p.1 j ≠ p.2 j} :=
  ⟨fun p ↦ ⟨(p.fst, p.snd), p.compat⟩, fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem PairedWindow.equivSubtype_apply (k q : ℕ) (p : PairedWindow k q) :
    (PairedWindow.equivSubtype k q p).1 = (p.fst, p.snd) := by rfl

@[simp]
theorem PairedWindow.equivSubtype_symm_apply (k q : ℕ)
    (p : {p : LegalWindow k q × LegalWindow k q // ∀ j : Fin k, p.1 j ≠ p.2 j}) :
    (PairedWindow.equivSubtype k q).symm p = ⟨p.1.1, p.1.2, p.2⟩ := by rfl

/-- Computable decidable equality on `PairedWindow k q`. -/
instance instDecidableEqPairedWindow (k q : ℕ) : DecidableEq (PairedWindow k q) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.fst = p₂.fst ∧ p₁.snd = p₂.snd)
    ⟨fun h ↦ PairedWindow.ext h.1 h.2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Finite enumeration instance on `PairedWindow k q`. -/
instance instFintypePairedWindow (k q : ℕ) : Fintype (PairedWindow k q) :=
  Fintype.ofEquiv _ (PairedWindow.equivSubtype k q).symm

/-- Simultaneous shift transition on paired windows. -/
def pairedWindowStep {k q : ℕ} (p p' : PairedWindow k q) : Prop :=
  singleWindowStep p.fst p'.fst ∧ singleWindowStep p.snd p'.snd

@[simp, grind =]
theorem pairedWindowStep_iff {k q : ℕ} (p p' : PairedWindow k q) :
    pairedWindowStep p p' ↔ singleWindowStep p.fst p'.fst ∧ singleWindowStep p.snd p'.snd := by rfl

/-- Computable decidability of `pairedWindowStep`. -/
instance instDecidableRelPairedWindowStep (k q : ℕ) :
    DecidableRel (pairedWindowStep (k := k) (q := q)) :=
  fun p p' ↦ decidable_of_iff _ (pairedWindowStep_iff p p').symm

/-- The paired-window simultaneous-shift transfer matrix. -/
def pairedShiftMatrix (k q : ℕ) : Matrix (PairedWindow k q) (PairedWindow k q) ℤ :=
  Matrix.of fun p p' ↦ if pairedWindowStep p p' then 1 else 0

/-- Defining formula for `pairedShiftMatrix`. -/
theorem pairedShiftMatrix_def (k q : ℕ) :
    pairedShiftMatrix k q =
      Matrix.of fun p p' : PairedWindow k q ↦ if pairedWindowStep p p' then 1 else 0 := by rfl

@[simp]
theorem pairedShiftMatrix_apply (k q : ℕ) (p p' : PairedWindow k q) :
    pairedShiftMatrix k q p p' = if pairedWindowStep p p' then 1 else 0 := by rfl

/-- The half-turn swap involution `(w, w') ↦ (w', w)` on `PairedWindow k q`. -/
def pairedSwap {k q : ℕ} (p : PairedWindow k q) : PairedWindow k q :=
  ⟨p.snd, p.fst, fun j ↦ (p.compat j).symm⟩

/-- Unfolding lemma for `pairedSwap`. -/
theorem pairedSwap_def {k q : ℕ} (p : PairedWindow k q) :
    pairedSwap p = ⟨p.snd, p.fst, fun j ↦ (p.compat j).symm⟩ := by rfl

@[simp]
theorem pairedSwap_fst {k q : ℕ} (p : PairedWindow k q) : (pairedSwap p).fst = p.snd := by rfl

@[simp]
theorem pairedSwap_snd {k q : ℕ} (p : PairedWindow k q) : (pairedSwap p).snd = p.fst := by rfl

@[simp]
theorem pairedSwap_pairedSwap {k q : ℕ} (p : PairedWindow k q) :
    pairedSwap (pairedSwap p) = p := by rfl

/-- The permutation matrix of the swap involution `pairedSwap`. -/
def pairedSwapMatrix (k q : ℕ) : Matrix (PairedWindow k q) (PairedWindow k q) ℤ :=
  Matrix.of fun p p' ↦ if pairedSwap p = p' then 1 else 0

/-- Defining formula for `pairedSwapMatrix`. -/
theorem pairedSwapMatrix_def (k q : ℕ) :
    pairedSwapMatrix k q =
      Matrix.of fun p p' : PairedWindow k q ↦ if pairedSwap p = p' then 1 else 0 := by rfl

@[simp]
theorem pairedSwapMatrix_apply (k q : ℕ) (p p' : PairedWindow k q) :
    pairedSwapMatrix k q p p' = if pairedSwap p = p' then 1 else 0 := by rfl

/-- The swap permutation matrix is an involution: `J * J = 1`. -/
theorem pairedSwapMatrix_mul_self (k q : ℕ) :
    pairedSwapMatrix k q * pairedSwapMatrix k q = 1 := by
  ext p p'; rw [Matrix.mul_apply, Finset.sum_eq_single (pairedSwap p)]
  · by_cases h : p = p'
    · subst h; simp
    · simp [Matrix.one_apply_ne h, h]
  · intro r _ hr; simp [hr.symm]
  · simp

/-- The swap matrix commutes with the paired-shift matrix: `J * M = M * J`. -/
theorem pairedSwapMatrix_comm_pairedShiftMatrix (k q : ℕ) :
    pairedSwapMatrix k q * pairedShiftMatrix k q =
      pairedShiftMatrix k q * pairedSwapMatrix k q := by
  ext p p'; rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (pairedSwap p),
    Finset.sum_eq_single (pairedSwap p')]
  · simp only [pairedSwapMatrix_apply, pairedShiftMatrix_apply, pairedSwap_pairedSwap, ↓reduceIte,
      one_mul, mul_one, pairedWindowStep_iff, pairedSwap_fst, pairedSwap_snd]
    exact ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro r _ hr
    simp [show pairedSwap r ≠ p' from fun h ↦ hr (by rw [← h, pairedSwap_pairedSwap])]
  · simp
  · intro r _ hr; simp [hr.symm]
  · simp

end WindowAutomata

end Papers.arxiv_2509_05845

end
