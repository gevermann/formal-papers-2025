module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2505_04920.Forcing

import Papers.arxiv_2505_04920.MaxDegree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The $3$-Sudoku Number of Classical Bipartite Graph Families

Formalization under standard Lean axioms of Theorem 2.1(i)--(v) of Nair, Lakshmanan S., and
Arumugam (`arXiv:2505.04920v1`, `k-sudoku_number.tex`, lines
94--133): exact $3$-Sudoku number evaluations for paths `pathGraph n`, even cycles
`cycleGraph (2 * n)`, stars `starGraph r` / `completeBipartiteGraph (Fin 1) (Fin n)`, complete
bipartite graphs `completeBipartiteGraph (Fin m) (Fin n)`, and bistars (double stars)
`doubleStar m n`.

## Main declarations

- **Shared `pathGraph` / `cycleGraph` helpers**: `degree_pathGraph_le_two`,
  `isLeaf_pathGraph_zero`, `isLeaf_pathGraph_last`, `isBipartite_cycleGraph_two_mul`,
  `degree_cycleGraph_of_three_le`.
- **Paths (`pathGraph n`)**: `kSudokuNumber_pathGraph_three`,
  `kSudokuNumber_pathGraph_three_eq_ceil`.
- **Even cycles (`cycleGraph (2 * n)`)**: `kSudokuNumber_cycleGraph_two_mul_three`.
- **Stars and complete bipartite graphs (`starGraph`, `completeBipartiteGraph`)**:
  `kSudokuNumber_starGraph_three`, `kSudokuNumber_completeBipartiteGraph_one_three`,
  `kSudokuNumber_completeBipartiteGraph_three`.
- **Bistars / double stars (`doubleStar m n`)**: `kSudokuNumber_doubleStar_one_one_three`,
  `kSudokuNumber_doubleStar_three_of_ne_one_one`, `kSudokuNumber_doubleStar_three`.

## Source correspondence

Corresponds to Theorem 2.1 (`\label{thm2}`, lines 94--133) of `k-sudoku_number.tex`
(`arXiv:2505.04920v1`):
- (i) `kSudokuNumber_pathGraph_three`, `kSudokuNumber_pathGraph_three_eq_ceil`
- (ii) `kSudokuNumber_cycleGraph_two_mul_three`
- (iii) `kSudokuNumber_starGraph_three`, `kSudokuNumber_completeBipartiteGraph_one_three`
- (iv) `kSudokuNumber_completeBipartiteGraph_three`
- (v) `kSudokuNumber_doubleStar_one_one_three`, `kSudokuNumber_doubleStar_three_of_ne_one_one`,
  `kSudokuNumber_doubleStar_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

/-! ### 1. Path Graphs (`pathGraph n`) -/

section PathGraph

/-- Every vertex of `pathGraph n` has degree at most `2`. -/
lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  have hsub : ((pathGraph n).neighborFinset i).image Fin.val ⊆ {i.val - 1, i.val + 1} := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    rw [mem_neighborFinset, pathGraph_adj] at hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hj with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  calc (pathGraph n).degree i
      = ((pathGraph n).neighborFinset i).card := (card_neighborFinset_eq_degree _ _).symm
    _ = (((pathGraph n).neighborFinset i).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ({i.val - 1, i.val + 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Endpoint `0` of `pathGraph n` (`2 ≤ n`) is a leaf. -/
lemma isLeaf_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsLeaf ⟨0, by omega⟩ := by
  rw [isLeaf_iff]
  refine ⟨⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl rfl), fun w hw ↦ ?_⟩
  rcases pathGraph_adj.mp hw with h | h <;> exact Fin.ext (by dsimp at h ⊢; omega)

/-- Endpoint `n - 1` of `pathGraph n` (`2 ≤ n`) is a leaf. -/
lemma isLeaf_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsLeaf ⟨n - 1, by omega⟩ := by
  rw [isLeaf_iff]
  refine ⟨⟨n - 2, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega)), fun w hw ↦ ?_⟩
  rcases pathGraph_adj.mp hw with h | h <;> exact Fin.ext (by dsimp at h ⊢; omega)

/-- For every `n ≥ 1`, the `3`-Sudoku number of the path graph `pathGraph n` on `n` vertices equals
`(n + 2) / 2`. -/
theorem kSudokuNumber_pathGraph_three {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).kSudokuNumber 3 = (n + 2) / 2 := by
  let c : (pathGraph n).Coloring (Fin 3) :=
    Coloring.mk
      (fun i ↦ if i.val % 2 = 0 then (if (i.val / 2) % 2 = 0 then 0 else 1) else 2)
      fun {u v} huv ↦ by
        rcases pathGraph_adj.mp huv with h | h
        · by_cases hu : u.val % 2 = 0
          · have hv : v.val % 2 ≠ 0 := by omega
            simp only [hu, hv, ↓reduceIte]
            split_ifs <;> decide
          · have hv : v.val % 2 = 0 := by omega
            simp only [hu, hv, ↓reduceIte]
            split_ifs <;> decide
        · by_cases hu : u.val % 2 = 0
          · have hv : v.val % 2 ≠ 0 := by omega
            simp only [hu, hv, ↓reduceIte]
            split_ifs <;> decide
          · have hv : v.val % 2 = 0 := by omega
            simp only [hu, hv, ↓reduceIte]
            split_ifs <;> decide
  apply le_antisymm
  · let S : Set (Fin n) := {i : Fin n | i.val % 2 = 0 ∨ i.val = n - 1}
    have hle := kSudokuNumber_le_of_forall_eq (S := S) c fun c' hc' v ↦ by
      by_cases hv : v ∈ S
      · exact hc' v hv
      · simp only [S, Set.mem_ofPred_eq, not_or] at hv
        let u₁ : Fin n := ⟨v.val - 1, by omega⟩
        let u₂ : Fin n := ⟨v.val + 1, by omega⟩
        have hu₁S : u₁ ∈ S := Or.inl (by dsimp [u₁]; omega)
        have hu₂S : u₂ ∈ S := Or.inl (by dsimp [u₂]; omega)
        have hadj₁ : (pathGraph n).Adj v u₁ := pathGraph_adj.mpr (Or.inr (by dsimp [u₁]; omega))
        have hadj₂ : (pathGraph n).Adj v u₂ := pathGraph_adj.mpr (Or.inl rfl)
        have hne_col : c u₁ ≠ c u₂ := by
          have he₁ : u₁.val % 2 = 0 := by dsimp [u₁]; omega
          have he₂ : u₂.val % 2 = 0 := by dsimp [u₂]; omega
          change (if u₁.val % 2 = 0 then (if (u₁.val / 2) % 2 = 0 then (0 : Fin 3) else 1) else 2) ≠
            (if u₂.val % 2 = 0 then (if (u₂.val / 2) % 2 = 0 then 0 else 1) else 2)
          simp only [he₁, he₂, ↓reduceIte]
          by_cases hmod : (u₁.val / 2) % 2 = 0
          · have hmod₂ : (u₂.val / 2) % 2 ≠ 0 := by dsimp [u₁, u₂] at hmod ⊢; omega
            simp only [hmod, hmod₂, ↓reduceIte]; decide
          · have hmod₂ : (u₂.val / 2) % 2 = 0 := by dsimp [u₁, u₂] at hmod ⊢; omega
            simp only [hmod, hmod₂, ↓reduceIte]; decide
        exact eq_of_adj_two_colors hadj₁ hadj₂ (hc' u₁ hu₁S) (hc' u₂ hu₂S) hne_col
    let φ : Fin n → Fin ((n + 2) / 2) := fun i ↦ ⟨(i.val + 1) / 2, by omega⟩
    have hinj : Set.InjOn φ S := fun i hi j hj hij ↦ by
      have hval : (i.val + 1) / 2 = (j.val + 1) / 2 := congrArg Fin.val hij
      simp only [S, Set.mem_ofPred_eq] at hi hj
      exact Fin.ext (by omega)
    have hcardS : S.ncard ≤ (n + 2) / 2 := by
      have hmaps : Set.MapsTo φ S Set.univ := fun _ _ ↦ trivial
      have hnc := Set.ncard_le_ncard_of_injOn φ hmaps hinj Set.finite_univ
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hnc
    exact hle.trans hcardS
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · have hne : Nonempty (Fin 1) := ⟨0⟩
      have hdeg : (pathGraph 1).maxDegree = 0 :=
        Nat.eq_zero_of_le_zero <| (pathGraph 1).maxDegree_le_of_forall_degree_le 0 fun i ↦ by
          rw [← card_neighborFinset_eq_degree]
          have hempty : (pathGraph 1).neighborFinset i = ∅ := by
            ext j
            simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
            intro hadj
            rcases pathGraph_adj.mp hadj with h1 | h1 <;> omega
          rw [hempty, Finset.card_empty]
      have hcard := (kSudokuNumber_eq_card_iff (pathGraph 1) 3).mpr (by omega)
      simpa using hcard.ge
    · rw [le_kSudokuNumber_iff ⟨c⟩]
      intro S c₀ hS
      have hleaves := subset_of_isKSudokuColoring_of_three_le (by omega) hS
      have h0S : (⟨0, by omega⟩ : Fin n) ∈ S := hleaves (isLeaf_pathGraph_zero hn2)
      have hlastS : (⟨n - 1, by omega⟩ : Fin n) ∈ S := hleaves (isLeaf_pathGraph_last hn2)
      let f : Fin n → Fin n := fun x ↦
        if hx : x.val + 1 < n then ⟨x.val + 1, hx⟩ else ⟨0, by omega⟩
      have hmaps : Set.MapsTo f Sᶜ (S \ {⟨0, by omega⟩}) := fun x hx ↦ by
        rw [Set.mem_compl_iff] at hx
        have hx_ne : x.val ≠ n - 1 := fun h ↦
          hx ((Fin.ext h : x = ⟨n - 1, by omega⟩).symm ▸ hlastS)
        have hlt : x.val + 1 < n := by omega
        have hfx : f x = ⟨x.val + 1, hlt⟩ := dite_eq_left hlt
        refine ⟨?_, ?_⟩
        · by_contra hfxS
          have hadj : (pathGraph n).Adj x (f x) := by
            rw [hfx]; exact pathGraph_adj.mpr (Or.inl rfl)
          exact not_isKSudokuColoring_of_adj_degree_le (by omega) hS.isExtendablePartialColoring
            hadj hx hfxS (degree_pathGraph_le_two n x) (degree_pathGraph_le_two n (f x)) hS
        · rw [Set.mem_singleton_iff, hfx]
          intro h0
          have hv := congrArg Fin.val h0
          dsimp at hv
          omega
      have hinj : Set.InjOn f Sᶜ := fun x hx y hy hxy ↦ by
        rw [Set.mem_compl_iff] at hx hy
        have hx_lt : x.val + 1 < n := by
          have hx_ne : x.val ≠ n - 1 := fun h ↦
            hx ((Fin.ext h : x = ⟨n - 1, by omega⟩).symm ▸ hlastS)
          omega
        have hy_lt : y.val + 1 < n := by
          have hy_ne : y.val ≠ n - 1 := fun h ↦
            hy ((Fin.ext h : y = ⟨n - 1, by omega⟩).symm ▸ hlastS)
          omega
        have hfx : f x = ⟨x.val + 1, hx_lt⟩ := dite_eq_left hx_lt
        have hfy : f y = ⟨y.val + 1, hy_lt⟩ := dite_eq_left hy_lt
        rw [hfx, hfy] at hxy
        have hv := congrArg Fin.val hxy
        dsimp at hv
        exact Fin.ext (by omega)
      have hsc : Sᶜ.ncard ≤ (S \ {⟨0, by omega⟩}).ncard :=
        Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.toFinite _)
      have hsdiff : (S \ {⟨0, by omega⟩}).ncard + 1 = S.ncard :=
        Set.ncard_sdiff_singleton_add_one h0S (Set.toFinite S)
      have htot : S.ncard + Sᶜ.ncard = n := by
        simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S
      omega

/-- Rational-ceiling formulation of the `3`-Sudoku number of `pathGraph n`: for every `n ≥ 1`,
`(pathGraph n).kSudokuNumber 3 = ⌈((n : ℚ) + 1) / 2⌉₊`. -/
theorem kSudokuNumber_pathGraph_three_eq_ceil {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).kSudokuNumber 3 = ⌈((n : ℚ) + 1) / 2⌉₊ := by
  rw [kSudokuNumber_pathGraph_three hn]
  symm
  refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
  · have hle : n + 1 ≤ 2 * ((n + 2) / 2) := by omega
    have hrat : ((n : ℚ) + 1) ≤ 2 * (((n + 2) / 2 : ℕ) : ℚ) := by exact_mod_cast hle
    linarith
  · have hlt : 2 * ((n + 2) / 2 - 1) < n + 1 := by omega
    have hrat : ((((n + 2) / 2 - 1 : ℕ) : ℚ)) < ((n : ℚ) + 1) / 2 := by
      have hcast : 2 * ((((n + 2) / 2 - 1 : ℕ) : ℚ)) < (n : ℚ) + 1 := by exact_mod_cast hlt
      linarith
    have hceil : (n + 2) / 2 - 1 < ⌈((n : ℚ) + 1) / 2⌉₊ := Nat.lt_ceil.mpr hrat
    omega

end PathGraph

/-! ### 2. Even Cycle Graphs (`cycleGraph (2 * n)`) -/

section EvenCycle

private lemma val_add_one_fin_two_mul {n : ℕ} [NeZero (2 * n)] (hn : 1 ≤ n)
    (u : Fin (2 * n)) :
    (u + 1).val = if u.val + 1 < 2 * n then u.val + 1 else 0 := by
  have h1 : (1 : Fin (2 * n)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  by_cases hlt : u.val + 1 < 2 * n
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · have heq : u.val + 1 = 2 * n := by omega
    simp [heq]

/-- Every even cycle `cycleGraph (2 * n)` (`2 ≤ n`) is bipartite. -/
lemma isBipartite_cycleGraph_two_mul {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n)).IsBipartite := by
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} huv ↦ ?_⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    rw [val_add_one_fin_two_mul (by omega) u] at hval
    split_ifs at hval <;> omega
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    rw [val_add_one_fin_two_mul (by omega) v] at hval
    split_ifs at hval <;> omega

/-- Every vertex in `cycleGraph m` (`3 ≤ m`) has degree `2`. -/
lemma degree_cycleGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) (v : Fin m) :
    (cycleGraph m).degree v = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma kSudokuNumber_cycleGraph_two_mul_three_le_of_even_clues {n : ℕ} [NeZero (2 * n)]
    (hn : 2 ≤ n) (c : (cycleGraph (2 * n)).Coloring (Fin 3))
    (hne : ∀ v : Fin (2 * n), v.val % 2 = 1 → c ⟨v.val - 1, by omega⟩ ≠ c (v + 1)) :
    (cycleGraph (2 * n)).kSudokuNumber 3 ≤ n := by
  let S : Set (Fin (2 * n)) := {v : Fin (2 * n) | v.val % 2 = 0}
  have hcardS : S.ncard = n := by
    have hS_eq : S = Set.range (fun k : Fin n ↦ (⟨2 * k.val, by omega⟩ : Fin (2 * n))) := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun hv ↦ ⟨⟨v.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩, ?_⟩
      rintro ⟨k, rfl⟩
      dsimp
      omega
    rw [hS_eq, Set.ncard_range_of_injective (fun a b h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle := kSudokuNumber_le_of_forall_eq (S := S) c fun c' hc' v ↦ by
    by_cases hv : v ∈ S
    · exact hc' v hv
    · have hv_odd : v.val % 2 = 1 := by simp only [S, Set.mem_ofPred_eq] at hv; omega
      let u₁ : Fin (2 * n) := ⟨v.val - 1, by omega⟩
      let u₂ : Fin (2 * n) := v + 1
      have hv_eq : v = u₁ + 1 := by
        ext; rw [val_add_one_fin_two_mul (by omega) u₁]; dsimp [u₁]; split_ifs <;> omega
      have hadj₁ : (cycleGraph (2 * n)).Adj v u₁ :=
        (hv_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) u₁).symm
      have hadj₂ : (cycleGraph (2 * n)).Adj v u₂ :=
        TauCeti.cycleGraph_adj_add_one (by omega) v
      have hu₁S : u₁ ∈ S := by simp only [S, Set.mem_ofPred_eq, u₁]; omega
      have hu₂S : u₂ ∈ S := by
        change (v + 1).val % 2 = 0
        rw [val_add_one_fin_two_mul (by omega) v]
        split_ifs <;> omega
      exact eq_of_adj_two_colors hadj₁ hadj₂ (hc' u₁ hu₁S) (hc' u₂ hu₂S) (hne v hv_odd)
  exact hle.trans_eq hcardS

private lemma kSudokuNumber_cycleGraph_two_mul_three_le_of_even {n : ℕ} (hn : 2 ≤ n)
    (hpar : n % 2 = 0) :
    (cycleGraph (2 * n)).kSudokuNumber 3 ≤ n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let c : (cycleGraph (2 * n)).Coloring (Fin 3) :=
    Coloring.mk
      (fun v ↦ if v.val % 2 = 0 then (if (v.val / 2) % 2 = 0 then 0 else 1) else 2)
      fun {u v} huv ↦ by
        have hstep : ∀ x : Fin (2 * n),
            (if x.val % 2 = 0 then (if (x.val / 2) % 2 = 0 then (0 : Fin 3) else 1) else 2) ≠
            (if (x + 1).val % 2 = 0 then (if ((x + 1).val / 2) % 2 = 0 then 0 else 1)
              else 2) := fun x ↦ by
          rw [val_add_one_fin_two_mul (by omega) x]
          by_cases hx : x.val % 2 = 0
          · have hlt : x.val + 1 < 2 * n := by omega
            have hx1 : (x.val + 1) % 2 ≠ 0 := by omega
            simp only [hx, hlt, hx1, ↓reduceIte]; split_ifs <;> decide
          · by_cases hlt : x.val + 1 < 2 * n
            · have hx1 : (x.val + 1) % 2 = 0 := by omega
              simp only [hx, hlt, hx1, ↓reduceIte]; split_ifs <;> decide
            · simp only [hx, hlt, Nat.zero_mod, ↓reduceIte]; decide
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
        · exact hstep u
        · exact (hstep v).symm
  refine kSudokuNumber_cycleGraph_two_mul_three_le_of_even_clues hn c fun v hv_odd ↦ ?_
  let u₁ : Fin (2 * n) := ⟨v.val - 1, by omega⟩
  let u₂ : Fin (2 * n) := v + 1
  have he₁ : u₁.val % 2 = 0 := by dsimp [u₁]; omega
  have he₂ : u₂.val % 2 = 0 := by
    dsimp [u₂]; rw [val_add_one_fin_two_mul (by omega) v]; split_ifs <;> omega
  change (if u₁.val % 2 = 0 then (if (u₁.val / 2) % 2 = 0 then (0 : Fin 3) else 1) else 2) ≠
    (if u₂.val % 2 = 0 then (if (u₂.val / 2) % 2 = 0 then 0 else 1) else 2)
  simp only [he₁, he₂, ↓reduceIte]
  have hk_eq : u₁.val / 2 = v.val / 2 := by dsimp [u₁]; omega
  by_cases hlt : v.val + 1 < 2 * n
  · have hk₂_eq : u₂.val / 2 = v.val / 2 + 1 := by
      dsimp [u₂]; rw [val_add_one_fin_two_mul (by omega) v]; simp [hlt]; omega
    rw [hk_eq, hk₂_eq]
    by_cases hm1 : (v.val / 2) % 2 = 0
    · have hm2 : (v.val / 2 + 1) % 2 ≠ 0 := by omega
      simp only [hm1, hm2, ↓reduceIte]; decide
    · have hm2 : (v.val / 2 + 1) % 2 = 0 := by omega
      simp only [hm1, hm2, ↓reduceIte]; decide
  · have hk₁_odd : (u₁.val / 2) % 2 ≠ 0 := by have hv_lt := v.isLt; dsimp [u₁]; omega
    have hk₂_zero : u₂.val / 2 = 0 := by
      dsimp [u₂]; rw [val_add_one_fin_two_mul (by omega) v]; simp [hlt]
    simp only [hk₁_odd, hk₂_zero, Nat.zero_mod, ↓reduceIte]; decide

private lemma kSudokuNumber_cycleGraph_two_mul_three_le_of_odd {n : ℕ} (hn : 2 ≤ n)
    (hn_odd : n % 2 = 1) :
    (cycleGraph (2 * n)).kSudokuNumber 3 ≤ n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let f_col : ℕ → Fin 3 := fun m ↦
    if m % 2 = 0 then
      if m / 2 < n - 1 then (if (m / 2) % 2 = 0 then 0 else 1) else 2
    else
      if m / 2 < n - 2 then 2 else if m / 2 = n - 2 then 0 else 1
  have hf_step : ∀ x : Fin (2 * n), f_col x.val ≠ f_col (x + 1).val := fun x ↦ by
    rw [val_add_one_fin_two_mul (by omega) x]
    by_cases hx : x.val % 2 = 0
    · have hlt : x.val + 1 < 2 * n := by omega
      have hx1 : (x.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (x.val + 1) / 2 = x.val / 2 := by omega
      simp only [f_col, hx, hlt, hx1, hdiv, ↓reduceIte]
      by_cases hk2 : x.val / 2 < n - 2
      · have hk1 : x.val / 2 < n - 1 := by omega
        simp only [hk2, hk1, ↓reduceIte]; split_ifs <;> decide
      · by_cases hkeq : x.val / 2 = n - 2
        · rw [hkeq]
          have hk1 : n - 2 < n - 1 := by omega
          have hk2' : ¬ (n - 2 < n - 2) := Nat.lt_irrefl _
          have hk_odd : (n - 2) % 2 ≠ 0 := by omega
          simp only [hk1, hk2', hk_odd, ↓reduceIte]; decide
        · have hk1 : ¬ (x.val / 2 < n - 1) := by have := x.isLt; omega
          simp only [hk2, hkeq, hk1, ↓reduceIte]; decide
    · by_cases hlt : x.val + 1 < 2 * n
      · have hx1 : (x.val + 1) % 2 = 0 := by omega
        have hdiv : (x.val + 1) / 2 = x.val / 2 + 1 := by omega
        simp only [f_col, hx, hlt, hx1, hdiv, ↓reduceIte]
        by_cases hk2 : x.val / 2 < n - 2
        · have hk1 : x.val / 2 + 1 < n - 1 := by omega
          simp only [hk2, hk1, ↓reduceIte]; split_ifs <;> decide
        · have hkeq : x.val / 2 = n - 2 := by omega
          rw [hkeq]
          have hk2' : ¬ (n - 2 < n - 2) := Nat.lt_irrefl _
          have hk1 : ¬ (n - 2 + 1 < n - 1) := by omega
          simp only [hk2', hk1, ↓reduceIte]; decide
      · have hkeq1 : ¬ (x.val / 2 < n - 2) := by omega
        have hkeq2 : x.val / 2 ≠ n - 2 := by omega
        have h0lt : 0 < n - 1 := by omega
        simp only [f_col, hx, hlt, hkeq1, hkeq2, Nat.zero_mod, Nat.zero_div, h0lt, ↓reduceIte]
        decide
  let c : (cycleGraph (2 * n)).Coloring (Fin 3) :=
    Coloring.mk (fun v ↦ f_col v.val) fun {u v} huv ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
      · exact hf_step u
      · exact (hf_step v).symm
  refine kSudokuNumber_cycleGraph_two_mul_three_le_of_even_clues hn c fun v hv_odd ↦ ?_
  let u₁ : Fin (2 * n) := ⟨v.val - 1, by omega⟩
  let u₂ : Fin (2 * n) := v + 1
  change f_col u₁.val ≠ f_col u₂.val
  have he₁ : u₁.val % 2 = 0 := by dsimp [u₁]; omega
  have he₂ : u₂.val % 2 = 0 := by
    dsimp [u₂]; rw [val_add_one_fin_two_mul (by omega) v]; split_ifs <;> omega
  have hk_eq : u₁.val / 2 = v.val / 2 := by dsimp [u₁]; omega
  by_cases hlt : v.val + 1 < 2 * n
  · have hu₂_val : u₂.val = v.val + 1 := by
      dsimp [u₂]; rw [val_add_one_fin_two_mul (by omega) v]; simp [hlt]
    have hk₂_eq : u₂.val / 2 = v.val / 2 + 1 := by omega
    simp only [f_col, he₁, he₂, hk_eq, hk₂_eq, ↓reduceIte]
    by_cases hk2 : v.val / 2 < n - 2
    · have hk1a : v.val / 2 < n - 1 := by omega
      have hk1b : v.val / 2 + 1 < n - 1 := by omega
      simp only [hk1a, hk1b, ↓reduceIte]
      by_cases hm : (v.val / 2) % 2 = 0
      · have hm' : (v.val / 2 + 1) % 2 ≠ 0 := by omega
        simp only [hm, hm', ↓reduceIte]; decide
      · have hm' : (v.val / 2 + 1) % 2 = 0 := by omega
        simp only [hm, hm', ↓reduceIte]; decide
    · have hkeq : v.val / 2 = n - 2 := by omega
      have hk1a : v.val / 2 < n - 1 := by omega
      have hk1b : ¬ (v.val / 2 + 1 < n - 1) := by omega
      simp only [hk1a, hk1b, ↓reduceIte]; split_ifs <;> decide
  · have hu₂_val : u₂.val = 0 := by
      dsimp [u₂]; rw [val_add_one_fin_two_mul (by omega) v]; simp [hlt]
    have hk1a : ¬ (v.val / 2 < n - 1) := by have := v.isLt; omega
    have h0lt : 0 < n - 1 := by omega
    simp only [f_col, he₁, hk_eq, hk1a, hu₂_val, Nat.zero_mod, Nat.zero_div, h0lt, ↓reduceIte]
    decide

/-- For every `n ≥ 2`, the `3`-Sudoku number of the even cycle `cycleGraph (2 * n)` equals `n`. -/
theorem kSudokuNumber_cycleGraph_two_mul_three {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n)).kSudokuNumber 3 = n := by
  classical
  have : NeZero (2 * n) := ⟨by omega⟩
  have hcol3 : (cycleGraph (2 * n)).Colorable 3 :=
    (isBipartite_cycleGraph_two_mul hn).mono (by omega)
  apply le_antisymm
  · by_cases hpar : n % 2 = 0
    · exact kSudokuNumber_cycleGraph_two_mul_three_le_of_even hn hpar
    · exact kSudokuNumber_cycleGraph_two_mul_three_le_of_odd hn (by omega)
  · rw [le_kSudokuNumber_iff hcol3]
    intro S c₀ hS
    let g : Fin n → Fin (2 * n) := fun i ↦
      if (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ∈ S then ⟨2 * i.val, by omega⟩
      else ⟨2 * i.val + 1, by omega⟩
    have hg_mem : ∀ i : Fin n, g i ∈ S := fun i ↦ by
      by_cases hi : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ∈ S
      · simp [g, hi]
      · simp only [g, hi, ↓reduceIte]
        by_contra hi1
        let x : Fin (2 * n) := ⟨2 * i.val, by omega⟩
        let y : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
        have hy_eq : y = x + 1 := by
          ext; rw [val_add_one_fin_two_mul (by omega) x]; dsimp [x, y]
          have hlt : 2 * i.val + 1 < 2 * n := by omega
          simp [hlt]
        have hadj : (cycleGraph (2 * n)).Adj x y :=
          hy_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) x
        exact not_isKSudokuColoring_of_adj_degree_le (by omega) hS.isExtendablePartialColoring
          hadj hi hi1 (degree_cycleGraph_of_three_le (by omega) x).le
          (degree_cycleGraph_of_three_le (by omega) y).le hS
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      have hdiv : ∀ k : Fin n, (g k).val / 2 = k.val := fun k ↦ by
        dsimp [g]; split_ifs <;> dsimp <;> omega
      exact Fin.ext ((hdiv i).symm.trans ((congrArg (fun z : Fin (2 * n) ↦ z.val / 2) hij).trans
        (hdiv j)))
    have hsub : Set.range g ⊆ S := by rintro _ ⟨i, rfl⟩; exact hg_mem i
    have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
    rwa [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle

end EvenCycle

/-! ### 3. Stars and Complete Bipartite Graphs -/

section CompleteBipartiteAndStar

/-- On any finite vertex type `V` with `3 ≤ Fintype.card V`, the `3`-Sudoku number of the star
graph `starGraph r` centered at `r : V` equals `Fintype.card V - 1`. -/
theorem kSudokuNumber_starGraph_three {V : Type*} [Fintype V] (r : V)
    (hV : 3 ≤ Fintype.card V) :
    (starGraph r).kSudokuNumber 3 = Fintype.card V - 1 := by
  classical
  have herase : 1 < (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := Finset.one_lt_card.mp herase
  have hw₁r : w₁ ≠ r := (Finset.mem_erase.mp hw₁).1
  have hw₂r : w₂ ≠ r := (Finset.mem_erase.mp hw₂).1
  let c : (starGraph r).Coloring (Fin 3) :=
    Coloring.mk (fun v ↦ if v = r then 2 else if v = w₁ then 0 else 1) fun {u v} huv ↦ by
      obtain ⟨hne, hcenter⟩ := starGraph_adj.mp huv
      rcases hcenter with rfl | rfl
      · simp only [↓reduceIte, hne.symm]; split_ifs <;> decide
      · simp only [hne, ↓reduceIte]; split_ifs <;> decide
  have hleafSet : (starGraph r).leafSet = ({r}ᶜ : Set V) := by
    ext v
    simp only [mem_leafSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hv hvr ↦ ?_, fun hvr ↦ ?_⟩
    · subst hvr
      exact hw₁₂ (hv.eq_of_adj (starGraph_center_adj hw₁r.symm) (starGraph_center_adj hw₂r.symm))
    · exact ⟨r, starGraph_center_adj' (Ne.symm hvr),
        fun u hu ↦ (starGraph_adj.mp hu).2.resolve_left hvr⟩
  have hncard_compl : ({r}ᶜ : Set V).ncard = Fintype.card V - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  apply le_antisymm
  · have hle := kSudokuNumber_le_of_forall_eq (S := ({r}ᶜ : Set V)) c fun c' hc' v ↦ by
      by_cases hvr : v = r
      · subst hvr
        have hc₁ : c w₁ = 0 := by
          change (if w₁ = v then (2 : Fin 3) else if w₁ = w₁ then 0 else 1) = 0
          simp [hw₁r]
        have hc₂ : c w₂ = 1 := by
          change (if w₂ = v then (2 : Fin 3) else if w₂ = w₁ then 0 else 1) = 1
          simp [hw₂r, hw₁₂.symm]
        exact eq_of_adj_two_colors (starGraph_center_adj hw₁r.symm)
          (starGraph_center_adj hw₂r.symm) (hc' w₁ hw₁r) (hc' w₂ hw₂r)
          (by rw [hc₁, hc₂]; decide)
      · exact hc' v hvr
    exact hle.trans_eq hncard_compl
  · have hge := ncard_leafSet_le_kSudokuNumber (G := starGraph r) ⟨c⟩ (by omega)
    rwa [hleafSet, hncard_compl] at hge

/-- For every `n ≥ 2`, the `3`-Sudoku number of the star `completeBipartiteGraph (Fin 1) (Fin n)`
equals `n`. -/
theorem kSudokuNumber_completeBipartiteGraph_one_three {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin n)).kSudokuNumber 3 = n := by
  have heq : completeBipartiteGraph (Fin 1) (Fin n) =
      starGraph (Sum.inl 0 : Fin 1 ⊕ Fin n) := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j'
    · rw [Subsingleton.elim i 0, Subsingleton.elim i' 0]; simp
    · rw [Subsingleton.elim i 0]; simp [starGraph_adj]
    · rw [Subsingleton.elim i' 0]; simp [starGraph_adj]
    · simp [starGraph_adj]
  have hcard : Fintype.card (Fin 1 ⊕ Fin n) = 1 + n := by simp
  rw [heq, kSudokuNumber_starGraph_three (Sum.inl 0) (by omega), hcard]
  omega

/-- For `2 ≤ m ≤ n`, the `3`-Sudoku number of the complete bipartite graph
`completeBipartiteGraph (Fin m) (Fin n)` equals `m`. -/
theorem kSudokuNumber_completeBipartiteGraph_three {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).kSudokuNumber 3 = m := by
  let c : (completeBipartiteGraph (Fin m) (Fin n)).Coloring (Fin 3) :=
    Coloring.mk
      (fun x ↦ match x with
        | .inl i => if i.val = 0 then 0 else 1
        | .inr _ => 2)
      fun {u v} huv ↦ by
        rcases u with i | j <;> rcases v with i' | j'
        · simp at huv
        · change (if i.val = 0 then (0 : Fin 3) else 1) ≠ 2; split_ifs <;> decide
        · change (2 : Fin 3) ≠ if i'.val = 0 then 0 else 1; split_ifs <;> decide
        · simp at huv
  apply le_antisymm
  · let S : Set (Fin m ⊕ Fin n) := Set.range Sum.inl
    have hcardS : S.ncard = m := by
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hle := kSudokuNumber_le_of_forall_eq (S := S) c fun c' hc' v ↦ by
      rcases v with i | j
      · exact hc' (.inl i) ⟨i, rfl⟩
      · let u₁ : Fin m ⊕ Fin n := .inl ⟨0, by omega⟩
        let u₂ : Fin m ⊕ Fin n := .inl ⟨1, by omega⟩
        have hadj₁ : (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inr j) u₁ := by simp [u₁]
        have hadj₂ : (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inr j) u₂ := by simp [u₂]
        have hne_col : c u₁ ≠ c u₂ := by change (0 : Fin 3) ≠ 1; decide
        exact eq_of_adj_two_colors hadj₁ hadj₂ (hc' u₁ ⟨_, rfl⟩) (hc' u₂ ⟨_, rfl⟩) hne_col
    exact hle.trans_eq hcardS
  · rw [le_kSudokuNumber_iff ⟨c⟩]
    intro S c₀ hS
    obtain ⟨c₁, hc₁⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
    let Lcol : Finset (Fin 3) := Finset.univ.image (fun i : Fin m ↦ c₁ (.inl i))
    let Rcol : Finset (Fin 3) := Finset.univ.image (fun j : Fin n ↦ c₁ (.inr j))
    have hdisj : Disjoint Lcol Rcol := by
      rw [Finset.disjoint_left]
      intro col hL hR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hR
      exact c₁.valid (show (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inl i) (.inr j) by simp)
        heq.symm
    have hsum : Lcol.card + Rcol.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    rcases (by omega : Lcol.card ≤ 1 ∨ Rcol.card ≤ 1) with hL1 | hR1
    · let i₀ : Fin m := ⟨0, by omega⟩
      have hallL : ∀ i : Fin m, c₁ (.inl i) = c₁ (.inl i₀) := fun i ↦
        Finset.card_le_one.mp hL1
          (c₁ (.inl i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (c₁ (.inl i₀)) (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
      have hsub : Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n) ⊆ S := by
        rintro _ ⟨j, rfl⟩
        exact mem_of_isKSudokuColoring_of_forall_adj_eq hS hc₁ (a := c₁ (.inl i₀)) fun w hw ↦ by
          rcases w with i | j'
          · exact hallL i
          · simp at hw
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin] at hle
      omega
    · let j₀ : Fin n := ⟨0, by omega⟩
      have hallR : ∀ j : Fin n, c₁ (.inr j) = c₁ (.inr j₀) := fun j ↦
        Finset.card_le_one.mp hR1
          (c₁ (.inr j)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          (c₁ (.inr j₀)) (Finset.mem_image_of_mem _ (Finset.mem_univ j₀))
      have hsub : Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n) ⊆ S := by
        rintro _ ⟨i, rfl⟩
        exact mem_of_isKSudokuColoring_of_forall_adj_eq hS hc₁ (a := c₁ (.inr j₀)) fun w hw ↦ by
          rcases w with i' | j
          · simp at hw
          · exact hallR j
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rwa [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin] at hle

end CompleteBipartiteAndStar

/-! ### 4. Bistars / Double Stars (`doubleStar m n`) -/

section DoubleStar

/-- On the bistar `doubleStar 1 1` (isomorphic to `pathGraph 4`), the `3`-Sudoku number equals
`3`. -/
theorem kSudokuNumber_doubleStar_one_one_three : (doubleStar 1 1).kSudokuNumber 3 = 3 := by
  let e : doubleStar 1 1 ≃g pathGraph 4 :=
    (pathGraphTwoCoronaBotIsoDoubleStar 1).symm.trans pathGraphTwoCoronaBotFinOneIso
  rw [e.kSudokuNumber_eq, kSudokuNumber_pathGraph_three (by omega : 1 ≤ 4)]

private lemma kSudokuNumber_doubleStar_three_of_two_le_left {m n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) :
    (doubleStar m n).kSudokuNumber 3 = m + n := by
  let c : (doubleStar m n).Coloring (Fin 3) :=
    Coloring.mk
      (fun x ↦ match x with
        | .inl none => 2
        | .inl (some i) => if i.val = 0 then 0 else 1
        | .inr none => 1
        | .inr (some _) => 0)
      fun {u v} huv ↦ by
        rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j')
        · simp at huv
        · change (2 : Fin 3) ≠ if i'.val = 0 then 0 else 1; split_ifs <;> decide
        · change (2 : Fin 3) ≠ 1; decide
        · simp at huv
        · change (if i.val = 0 then (0 : Fin 3) else 1) ≠ 2; split_ifs <;> decide
        · simp at huv
        · simp at huv
        · simp at huv
        · change (1 : Fin 3) ≠ 2; decide
        · simp at huv
        · simp at huv
        · change (1 : Fin 3) ≠ 0; decide
        · simp at huv
        · simp at huv
        · change (0 : Fin 3) ≠ 1; decide
        · simp at huv
  apply le_antisymm
  · have hle := kSudokuNumber_le_of_forall_eq (S := (doubleStar m n).leafSet) c fun c' hc' v ↦ by
      have h_inl_none : c' (.inl none) = c (.inl none) := by
        let u₁ : Option (Fin m) ⊕ Option (Fin n) := .inl (some ⟨0, by omega⟩)
        let u₂ : Option (Fin m) ⊕ Option (Fin n) := .inl (some ⟨1, by omega⟩)
        have hadj₁ : (doubleStar m n).Adj (.inl none) u₁ := by simp [u₁]
        have hadj₂ : (doubleStar m n).Adj (.inl none) u₂ := by simp [u₂]
        have hu₁ : u₁ ∈ (doubleStar m n).leafSet := isLeaf_doubleStar_inl_some m n _
        have hu₂ : u₂ ∈ (doubleStar m n).leafSet := isLeaf_doubleStar_inl_some m n _
        have hne_col : c u₁ ≠ c u₂ := by change (0 : Fin 3) ≠ 1; decide
        exact eq_of_adj_two_colors hadj₁ hadj₂ (hc' u₁ hu₁) (hc' u₂ hu₂) hne_col
      rcases v with (_ | i) | (_ | j)
      · exact h_inl_none
      · exact hc' (.inl (some i)) (isLeaf_doubleStar_inl_some m n i)
      · let u₂ : Option (Fin m) ⊕ Option (Fin n) := .inr (some ⟨0, hn⟩)
        have hadj₁ : (doubleStar m n).Adj (.inr none) (.inl none) := by simp
        have hadj₂ : (doubleStar m n).Adj (.inr none) u₂ := by simp [u₂]
        have hu₂ : u₂ ∈ (doubleStar m n).leafSet := isLeaf_doubleStar_inr_some m n _
        have hne_col : c (.inl none) ≠ c u₂ := by change (2 : Fin 3) ≠ 0; decide
        exact eq_of_adj_two_colors hadj₁ hadj₂ h_inl_none (hc' u₂ hu₂) hne_col
      · exact hc' (.inr (some j)) (isLeaf_doubleStar_inr_some m n j)
    rwa [ncard_leafSet_doubleStar (by omega) hn] at hle
  · have hge := ncard_leafSet_le_kSudokuNumber (G := doubleStar m n) ⟨c⟩ (by omega)
    rwa [ncard_leafSet_doubleStar (by omega) hn] at hge

/-- For `1 ≤ m`, `1 ≤ n`, and `¬ (m = 1 ∧ n = 1)`, the `3`-Sudoku number of the bistar
`doubleStar m n` equals `m + n`. -/
theorem kSudokuNumber_doubleStar_three_of_ne_one_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : ¬ (m = 1 ∧ n = 1)) :
    (doubleStar m n).kSudokuNumber 3 = m + n := by
  by_cases hm2 : 2 ≤ m
  · exact kSudokuNumber_doubleStar_three_of_two_le_left hm2 hn
  · have hm1 : m = 1 := by omega
    subst hm1
    have hn2 : 2 ≤ n := by omega
    rw [(doubleStarCommIso 1 n).kSudokuNumber_eq,
      kSudokuNumber_doubleStar_three_of_two_le_left hn2 (by omega), add_comm]

/-- Complete evaluation of the `3`-Sudoku number of `doubleStar m n` for `1 ≤ m` and `1 ≤ n`:
equal to `3` when `m = 1 ∧ n = 1` and `m + n` otherwise. -/
theorem kSudokuNumber_doubleStar_three {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (doubleStar m n).kSudokuNumber 3 = if m = 1 ∧ n = 1 then 3 else m + n := by
  by_cases h : m = 1 ∧ n = 1
  · rcases h with ⟨rfl, rfl⟩
    simp [kSudokuNumber_doubleStar_one_one_three]
  · simp [h, kSudokuNumber_doubleStar_three_of_ne_one_one hm hn h]

end DoubleStar

end Papers.arxiv_2505_04920
