module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04233.Paths

/-!
# Flooding Characterization and $A_n(x)$ for $2 \times n$ Parallel Paths

Formalizes the first half of Section 4.1.2 of `arXiv:2504.04233`: the necessary and sufficient
characterization of flooding cascade sets of $P_{2, n}$ (`Combinatorics.Grid.rectGridGraph 2 n`),
the polynomial families $A_n(x)$ and $B_n(x)$, the decomposition
$F_{P_{2, n}}(x) = A_n(x) - B_n(x)$, and the base cases and linear recurrence for $A_n(x)$.

## Main declarations

- **Flooding characterization for $P_{2, n}$**:
  `Papers.«arxiv-2504.04233».isFloodingCascadeSet_rectGridGraph_two_iff_of_hasParallelPathProperty`,
  `Papers.«arxiv-2504.04233».isFloodingCascadeSet_rectGridGraph_two_iff`.
- **Parallel-path finsets and generating polynomials**:
  `parallelPathFinsets`, `nonFloodingParallelPathFinsets`, `parallelPathPolyA`,
  `parallelPathPolyB`, `floodPolynomial_rectGridGraph_two`.
- **Recurrence for $A_n(x)$**:
  `parallelPathPolyA_one`, `parallelPathPolyA_two`, `parallelPathPolyA_add_two`,
  `parallelPathPolyA_rec`.

## Source correspondence

Formalizes `\label{2xn flooding conditions}`, `\label{A formula}`, and the $A_n(x) - B_n(x)$
theorem from Section 4.1.2 of `arXiv:2504.04233` (`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open Combinatorics.Grid SimpleGraph

section TwoByNCharacterization

private lemma adj_rectGrid_two {n : ℕ} {u v : Fin 2 × Fin n}
    (h : ((u.1 : ℤ) - (v.1 : ℤ)).natAbs + ((u.2 : ℤ) - (v.2 : ℤ)).natAbs = 1) :
    (rectGridGraph 2 n).Adj u v := by
  rwa [rectGridGraph_adj, rectGridDist_def]

private lemma row_zero_ne_one {n : ℕ} (j j' : Fin n) : ((0 : Fin 2), j) ≠ (1, j') := fun h ↦ by
  have hv : (0 : ℕ) = 1 := congrArg (fun p : Fin 2 × Fin n ↦ (p.1 : ℕ)) h
  omega

private lemma gridCol_two_mem_or {n : ℕ} {S : Set (Fin 2 × Fin n)} {j : Fin n}
    (hne : (gridCol 2 j ∩ S).Nonempty) : (0, j) ∈ S ∨ (1, j) ∈ S := by
  obtain ⟨⟨⟨r, hr⟩, k⟩, hcol, hmem⟩ := hne
  have hk : k = j := mem_gridCol.mp hcol; subst hk
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact Or.inl hmem
  · exact Or.inr hmem

private lemma full_col_step {n : ℕ} {C : Set (Fin 2 × Fin n)} {j₀ j₁ : Fin n}
    (h0 : (0, j₀) ∈ cascadeClosure (rectGridGraph 2 n) C)
    (h1 : (1, j₀) ∈ cascadeClosure (rectGridGraph 2 n) C)
    (hadj : ((j₀ : ℤ) - (j₁ : ℤ)).natAbs = 1)
    (hnext : (gridCol 2 j₁ ∩ C).Nonempty ∨
      ∃ j₂ : Fin n, j₂ ≠ j₀ ∧ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs = 1 ∧ (gridCol 2 j₂ ∩ C).Nonempty) :
    (0, j₁) ∈ cascadeClosure (rectGridGraph 2 n) C ∧
      (1, j₁) ∈ cascadeClosure (rectGridGraph 2 n) C := by
  have hmem : (0, j₁) ∈ cascadeClosure (rectGridGraph 2 n) C ∨
      (1, j₁) ∈ cascadeClosure (rectGridGraph 2 n) C := by
    rcases hnext with hc1 | ⟨j₂, hne20, hadj12, hc2⟩
    · exact (gridCol_two_mem_or hc1).imp (subset_cascadeClosure (rectGridGraph 2 n) C ·)
        (subset_cascadeClosure (rectGridGraph 2 n) C ·)
    · rcases gridCol_two_mem_or hc2 with h2 | h2
      · exact Or.inl (mem_cascadeClosure_of_adj h0
          (subset_cascadeClosure (rectGridGraph 2 n) C h2)
          (fun h ↦ hne20 (congrArg Prod.snd h).symm)
          (adj_rectGrid_two (by dsimp; omega)) (adj_rectGrid_two (by dsimp; omega)))
      · exact Or.inr (mem_cascadeClosure_of_adj h1
          (subset_cascadeClosure (rectGridGraph 2 n) C h2)
          (fun h ↦ hne20 (congrArg Prod.snd h).symm)
          (adj_rectGrid_two (by dsimp; omega)) (adj_rectGrid_two (by dsimp; omega)))
  rcases hmem with hmem0 | hmem1
  · exact ⟨hmem0, mem_cascadeClosure_of_adj h1 hmem0 (row_zero_ne_one _ _).symm
      (adj_rectGrid_two (by dsimp; omega)) (adj_rectGrid_two (by dsimp; omega))⟩
  · exact ⟨mem_cascadeClosure_of_adj h0 hmem1 (row_zero_ne_one _ _)
      (adj_rectGrid_two (by dsimp; omega)) (adj_rectGrid_two (by dsimp; omega)), hmem1⟩

private lemma propagate_col_right {n : ℕ} {C : Set (Fin 2 × Fin n)}
    (hP : HasParallelPathProperty C) {c : ℕ} (hc1 : c + 1 < n)
    (h0 : (0, ⟨c, Nat.lt_of_succ_lt hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C)
    (h1 : (1, ⟨c, Nat.lt_of_succ_lt hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C) :
    (0, ⟨c + 1, hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C ∧
      (1, ⟨c + 1, hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C := by
  let j₀ : Fin n := ⟨c, Nat.lt_of_succ_lt hc1⟩
  let j₁ : Fin n := ⟨c + 1, hc1⟩
  refine full_col_step h0 h1 (by dsimp [j₀, j₁]; omega) ?_
  by_cases hcol1 : (gridCol 2 j₁ ∩ C).Nonempty
  · exact Or.inl hcol1
  · have hc2 : c + 2 < n := by
      by_contra hge
      exact hcol1 ((Fin.ext (by dsimp [j₁]; omega) : j₁ = ⟨n - 1, _⟩) ▸ (hP.1 (by omega)).2)
    obtain ⟨v, hv12, hvC⟩ := hP.2 (c + 1) hc2
    exact Or.inr ⟨⟨c + 2, hc2⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀] at hv; omega,
      by dsimp [j₁]; omega,
      hv12.elim (fun hv1 ↦ (hcol1 ⟨v, hv1, hvC⟩).elim) fun hv2 ↦ ⟨v, hv2, hvC⟩⟩

private lemma propagate_col_left {n : ℕ} {C : Set (Fin 2 × Fin n)}
    (hP : HasParallelPathProperty C) {c : ℕ} (hc1 : c + 1 < n)
    (h0 : (0, ⟨c + 1, hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C)
    (h1 : (1, ⟨c + 1, hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C) :
    (0, ⟨c, Nat.lt_of_succ_lt hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C ∧
      (1, ⟨c, Nat.lt_of_succ_lt hc1⟩) ∈ cascadeClosure (rectGridGraph 2 n) C := by
  let j₀ : Fin n := ⟨c, Nat.lt_of_succ_lt hc1⟩
  let j₁ : Fin n := ⟨c + 1, hc1⟩
  refine full_col_step h0 h1 (by dsimp [j₀, j₁]; omega) ?_
  by_cases hcol0 : (gridCol 2 j₀ ∩ C).Nonempty
  · exact Or.inl hcol0
  · have hc0 : 0 < c := by
      by_contra hle
      exact hcol0 ((Fin.ext (by dsimp [j₀]; omega) : j₀ = ⟨0, _⟩) ▸ (hP.1 (by omega)).1)
    obtain ⟨v, hv_u, hvC⟩ := hP.2 (c - 1) (by omega)
    refine Or.inr ⟨⟨c - 1, by omega⟩,
      fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁] at hv; omega, by dsimp [j₀]; omega, ?_⟩
    rcases hv_u with hv_p | hv_0
    · exact ⟨v, hv_p, hvC⟩
    · exact (hcol0 ⟨v, (Fin.ext (by dsimp [j₀]; omega) : ⟨c - 1 + 1, _⟩ = j₀) ▸ hv_0, hvC⟩).elim

/-- Two-row separation invariant: no row-`0` vertex and row-`1` vertex lie in the same or
adjacent columns. -/
def RowSeparated {n : ℕ} (D : Set (Fin 2 × Fin n)) : Prop :=
  ∀ j j' : Fin n, (0, j) ∈ D → (1, j') ∈ D → 2 ≤ ((j : ℤ) - (j' : ℤ)).natAbs

lemma rowSeparated_def {n : ℕ} (D : Set (Fin 2 × Fin n)) :
    RowSeparated D =
      (∀ j j' : Fin n, (0, j) ∈ D → (1, j') ∈ D → 2 ≤ ((j : ℤ) - (j' : ℤ)).natAbs) := rfl

lemma mem_row_cascadeStep_of_rowSeparated {n : ℕ} {D : Set (Fin 2 × Fin n)}
    (hD : RowSeparated D) (r : Fin 2) {a : Fin n}
    (ha : (r, a) ∈ cascadeStep (rectGridGraph 2 n) D) :
    (r, a) ∈ D ∨
      ∃ a₁ a₂ : Fin n, (a₁ : ℕ) + 1 = a ∧ (a : ℕ) + 1 = a₂ ∧
        (r, a₁) ∈ D ∧ (r, a₂) ∈ D := by
  let opp : Fin 2 := if r = 0 then 1 else 0
  have hopp : ∀ x y : Fin n, (r, x) ∈ D → (opp, y) ∈ D →
      2 ≤ ((x : ℤ) - (y : ℤ)).natAbs := fun x y hx hy ↦ by
    rcases r with ⟨_ | _ | rv, hrv⟩
    · exact hD x y hx hy
    · have h := hD y x hy hx; omega
    · omega
  have hsame : ∀ u ∈ D, (rectGridGraph 2 n).Adj (r, a) u → u.1 ≠ r → u = (opp, a) :=
    fun u _ hadj hne ↦ by
      rw [rectGridGraph_adj, rectGridDist_def] at hadj
      rcases u with ⟨⟨ur, hur⟩, u₂⟩
      rcases r with ⟨_ | _ | rv, hrv⟩
      · have hur1 : ur = 1 := by have : ur ≠ 0 := fun h ↦ hne (Fin.ext h); omega
        subst hur1; exact Prod.ext rfl (Fin.ext (by dsimp at hadj ⊢; omega))
      · have hur0 : ur = 0 := by have : ur ≠ 1 := fun h ↦ hne (Fin.ext h); omega
        subst hur0; exact Prod.ext rfl (Fin.ext (by dsimp at hadj ⊢; omega))
      · omega
  rcases mem_cascadeStep.mp ha with haD | ⟨u, huD, w, hwD, hne, hau, haw⟩
  · exact Or.inl haD
  · have hu1 : u.1 = r := by
      by_contra hne_u
      have hu_eq := hsame u huD hau hne_u
      have hw1 : w.1 = r := by
        by_contra hne_w; exact hne (hu_eq.trans (hsame w hwD haw hne_w).symm)
      have hd := hopp w.2 a (hw1 ▸ hwD) (hu_eq ▸ huD)
      rw [rectGridGraph_adj, rectGridDist_def] at haw
      have h1 : (w.1 : ℕ) = (r : ℕ) := congrArg Fin.val hw1; dsimp at haw; omega
    have hw1 : w.1 = r := by
      by_contra hne_w
      have hd := hopp u.2 a (hu1 ▸ huD) ((hsame w hwD haw hne_w) ▸ hwD)
      rw [rectGridGraph_adj, rectGridDist_def] at hau
      have h1 : (u.1 : ℕ) = (r : ℕ) := congrArg Fin.val hu1; dsimp at hau; omega
    have hu' : (r, u.2) ∈ D := hu1 ▸ huD
    have hw' : (r, w.2) ∈ D := hw1 ▸ hwD
    have hne2 : (u.2 : ℕ) ≠ (w.2 : ℕ) := fun h ↦
      hne (Prod.ext (hu1.trans hw1.symm) (Fin.ext h))
    rw [rectGridGraph_adj, rectGridDist_def] at hau haw
    have hu1v : (u.1 : ℕ) = (r : ℕ) := congrArg Fin.val hu1
    have hw1v : (w.1 : ℕ) = (r : ℕ) := congrArg Fin.val hw1
    dsimp at hau haw
    rcases (by omega : (u.2 : ℕ) < (w.2 : ℕ) ∨ (w.2 : ℕ) < (u.2 : ℕ)) with hlt | hlt
    · exact Or.inr ⟨u.2, w.2, by omega, by omega, hu', hw'⟩
    · exact Or.inr ⟨w.2, u.2, by omega, by omega, hw', hu'⟩

private lemma rowSeparated_cascadeStep {n : ℕ} {D : Set (Fin 2 × Fin n)}
    (hD : RowSeparated D) : RowSeparated (cascadeStep (rectGridGraph 2 n) D) := by
  intro j j' hj hj'
  rcases mem_row_cascadeStep_of_rowSeparated hD 0 hj with hjD | ⟨j₁, j₂, hj1, hj2, hj1D, hj2D⟩
  · rcases mem_row_cascadeStep_of_rowSeparated hD 1 hj' with
      hj'D | ⟨j'₁, j'₂, hj'1, hj'2, hj'1D, hj'2D⟩
    · exact hD j j' hjD hj'D
    · have h1 := hD j j'₁ hjD hj'1D; have h2 := hD j j'₂ hjD hj'2D; omega
  · rcases mem_row_cascadeStep_of_rowSeparated hD 1 hj' with
      hj'D | ⟨j'₁, j'₂, hj'1, hj'2, hj'1D, hj'2D⟩
    · have h1 := hD j₁ j' hj1D hj'D; have h2 := hD j₂ j' hj2D hj'D; omega
    · have h11 := hD j₁ j'₁ hj1D hj'1D; have h12 := hD j₁ j'₂ hj1D hj'2D
      have h21 := hD j₂ j'₁ hj2D hj'1D; have h22 := hD j₂ j'₂ hj2D hj'2D; omega

/-- Given `1 ≤ n` and `HasParallelPathProperty C`, `C` floods `rectGridGraph 2 n` iff some
row-`0` vertex `(0, j) ∈ C` and some row-`1` vertex `(1, j') ∈ C` satisfy `|j - j'| ≤ 1`. -/
theorem isFloodingCascadeSet_rectGridGraph_two_iff_of_hasParallelPathProperty {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin 2 × Fin n)} (hC : HasParallelPathProperty C) :
    IsFloodingCascadeSet (rectGridGraph 2 n) C ↔
      ∃ j : Fin n, (0, j) ∈ C ∧
        ∃ j' : Fin n, ((j : ℤ) - (j' : ℤ)).natAbs ≤ 1 ∧ (1, j') ∈ C := by
  constructor
  · intro hflood; by_contra hnot
    have hsep : ∀ k : ℕ, RowSeparated (cascadeSeq (rectGridGraph 2 n) C k) := fun k ↦ by
      induction k with
      | zero => exact fun j j' hj0 hj1 ↦ by by_contra hlt; exact hnot ⟨j, hj0, j', by omega, hj1⟩
      | succ _ ih => exact rowSeparated_cascadeStep ih
    let j₀ : Fin n := ⟨0, hn⟩
    obtain ⟨k₁, hk₁⟩ := mem_cascadeClosure.mp
      ((isFloodingCascadeSet_iff.mp hflood).symm ▸ Set.mem_univ ((0 : Fin 2), j₀))
    obtain ⟨k₂, hk₂⟩ := mem_cascadeClosure.mp
      ((isFloodingCascadeSet_iff.mp hflood).symm ▸ Set.mem_univ ((1 : Fin 2), j₀))
    have hle := hsep (max k₁ k₂) j₀ j₀
      (cascadeSeq_mono_nat (rectGridGraph 2 n) C (le_max_left k₁ k₂) hk₁)
      (cascadeSeq_mono_nat (rectGridGraph 2 n) C (le_max_right k₁ k₂) hk₂)
    omega
  · rintro ⟨j, hj0, j', hdist, hj1⟩
    have h0_cl : (0, j) ∈ cascadeClosure (rectGridGraph 2 n) C :=
      subset_cascadeClosure (rectGridGraph 2 n) C hj0
    have hj'_cl : (1, j') ∈ cascadeClosure (rectGridGraph 2 n) C :=
      subset_cascadeClosure (rectGridGraph 2 n) C hj1
    have h1_cl : (1, j) ∈ cascadeClosure (rectGridGraph 2 n) C := by
      by_cases hjj : j = j'
      · exact hjj ▸ hj'_cl
      · have h1 : ((j : ℤ) - (j' : ℤ)).natAbs = 1 := by
          have : (j : ℕ) ≠ (j' : ℕ) := fun h ↦ hjj (Fin.ext h); omega
        exact mem_cascadeClosure_of_adj h0_cl hj'_cl (row_zero_ne_one _ _)
          (adj_rectGrid_two (by dsimp; omega)) (adj_rectGrid_two (by dsimp; omega))
    have hright : ∀ d : ℕ, ∀ hd : (j : ℕ) + d < n,
        (0, ⟨(j : ℕ) + d, hd⟩) ∈ cascadeClosure (rectGridGraph 2 n) C ∧
          (1, ⟨(j : ℕ) + d, hd⟩) ∈ cascadeClosure (rectGridGraph 2 n) C := by
      intro d; induction d with
      | zero => intro _; exact ⟨h0_cl, h1_cl⟩
      | succ d ih =>
        intro hd; obtain ⟨ha, hb⟩ := ih (by omega); exact propagate_col_right hC hd ha hb
    have hleft : ∀ d : ℕ, d ≤ (j : ℕ) →
        (0, ⟨(j : ℕ) - d, by have := j.isLt; omega⟩) ∈ cascadeClosure (rectGridGraph 2 n) C ∧
          (1, ⟨(j : ℕ) - d, by have := j.isLt; omega⟩) ∈ cascadeClosure (rectGridGraph 2 n) C := by
      intro d; induction d with
      | zero => intro _; exact ⟨h0_cl, h1_cl⟩
      | succ d ih =>
        intro hd; obtain ⟨ha, hb⟩ := ih (by omega)
        have hc1 : ((j : ℕ) - (d + 1)) + 1 < n := by have := j.isLt; omega
        have heq : (⟨((j : ℕ) - (d + 1)) + 1, hc1⟩ : Fin n) =
            ⟨(j : ℕ) - d, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        exact propagate_col_left hC hc1 (heq ▸ ha) (heq ▸ hb)
    rw [isFloodingCascadeSet_iff]
    refine Set.eq_univ_of_forall fun ⟨⟨r, hr⟩, k⟩ ↦ ?_
    have hk_col : (0, k) ∈ cascadeClosure (rectGridGraph 2 n) C ∧
        (1, k) ∈ cascadeClosure (rectGridGraph 2 n) C := by
      by_cases hjk : (j : ℕ) ≤ (k : ℕ)
      · obtain ⟨ha, hb⟩ := hright ((k : ℕ) - (j : ℕ)) (by have := k.isLt; omega)
        have heq : (⟨(j : ℕ) + ((k : ℕ) - (j : ℕ)), by have := k.isLt; omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp; omega)
        exact ⟨heq ▸ ha, heq ▸ hb⟩
      · obtain ⟨ha, hb⟩ := hleft ((j : ℕ) - (k : ℕ)) (by omega)
        have heq : (⟨(j : ℕ) - ((j : ℕ) - (k : ℕ)), by have := j.isLt; omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp; omega)
        exact ⟨heq ▸ ha, heq ▸ hb⟩
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact hk_col.1
    · exact hk_col.2

/-- Full characterization of flooding cascade sets of `rectGridGraph 2 n` (`1 ≤ n`). -/
theorem isFloodingCascadeSet_rectGridGraph_two_iff {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin 2 × Fin n)} :
    IsFloodingCascadeSet (rectGridGraph 2 n) C ↔
      HasParallelPathProperty C ∧
        ∃ j : Fin n, (0, j) ∈ C ∧
          ∃ j' : Fin n, ((j : ℤ) - (j' : ℤ)).natAbs ≤ 1 ∧ (1, j') ∈ C :=
  ⟨fun h ↦ ⟨hasParallelPathProperty_of_isFloodingCascadeSet (by omega) h,
      (isFloodingCascadeSet_rectGridGraph_two_iff_of_hasParallelPathProperty hn
        (hasParallelPathProperty_of_isFloodingCascadeSet (by omega) h)).mp h⟩,
    fun ⟨hP, hex⟩ ↦
      (isFloodingCascadeSet_rectGridGraph_two_iff_of_hasParallelPathProperty hn hP).mpr hex⟩

end TwoByNCharacterization

section ParallelPathPolynomials

/-- The finset $\mathcal{P}_n$ of all vertex subsets of `rectGridGraph 2 n` satisfying
`HasParallelPathProperty`. -/
noncomputable def parallelPathFinsets (n : ℕ) : Finset (Finset (Fin 2 × Fin n)) := by
  classical exact Finset.univ.filter fun C ↦ HasParallelPathProperty (C : Set (Fin 2 × Fin n))

@[simp, grind =] lemma mem_parallelPathFinsets {n : ℕ} {C : Finset (Fin 2 × Fin n)} :
    C ∈ parallelPathFinsets n ↔ HasParallelPathProperty (C : Set (Fin 2 × Fin n)) := by
  classical simp [parallelPathFinsets]

/-- The finset $\tilde{\mathcal{P}}_n$ of all non-flooding vertex subsets of `rectGridGraph 2 n`
satisfying `HasParallelPathProperty`. -/
noncomputable def nonFloodingParallelPathFinsets (n : ℕ) : Finset (Finset (Fin 2 × Fin n)) := by
  classical exact Finset.univ.filter fun C ↦
    HasParallelPathProperty (C : Set (Fin 2 × Fin n)) ∧
      ¬ IsFloodingCascadeSet (rectGridGraph 2 n) (C : Set (Fin 2 × Fin n))

@[simp, grind =] lemma mem_nonFloodingParallelPathFinsets {n : ℕ} {C : Finset (Fin 2 × Fin n)} :
    C ∈ nonFloodingParallelPathFinsets n ↔
      HasParallelPathProperty (C : Set (Fin 2 × Fin n)) ∧
        ¬ IsFloodingCascadeSet (rectGridGraph 2 n) (C : Set (Fin 2 × Fin n)) := by
  classical simp [nonFloodingParallelPathFinsets]

/-- The generating polynomial $A_n(x) = \sum_{C \in \mathcal{P}_n} x^{|C|} \in \mathbb{Z}[x]$. -/
noncomputable def parallelPathPolyA (n : ℕ) : Polynomial ℤ :=
  ∑ C ∈ parallelPathFinsets n, Polynomial.X ^ C.card

lemma parallelPathPolyA_def (n : ℕ) :
    parallelPathPolyA n = ∑ C ∈ parallelPathFinsets n, Polynomial.X ^ C.card := rfl

/-- The generating polynomial $B_n(x) = \sum_{C \in \tilde{\mathcal{P}}_n} x^{|C|} \in
\mathbb{Z}[x]$. -/
noncomputable def parallelPathPolyB (n : ℕ) : Polynomial ℤ :=
  ∑ C ∈ nonFloodingParallelPathFinsets n, Polynomial.X ^ C.card

lemma parallelPathPolyB_def (n : ℕ) :
    parallelPathPolyB n = ∑ C ∈ nonFloodingParallelPathFinsets n, Polynomial.X ^ C.card := rfl

/-- Decomposition $F_{P_{2, n}}(x) = A_n(x) - B_n(x)$ of the flood polynomial of
`rectGridGraph 2 n`. -/
theorem floodPolynomial_rectGridGraph_two (n : ℕ) :
    floodPolynomial (rectGridGraph 2 n) = parallelPathPolyA n - parallelPathPolyB n := by
  classical
  have hfl : (parallelPathFinsets n).filter
      (fun C : Finset (Fin 2 × Fin n) ↦
        IsFloodingCascadeSet (rectGridGraph 2 n) (C : Set (Fin 2 × Fin n))) =
      floodFinsets (rectGridGraph 2 n) := by
    ext C
    simp only [Finset.mem_filter, mem_parallelPathFinsets, mem_floodFinsets, and_iff_right_iff_imp]
    exact hasParallelPathProperty_of_isFloodingCascadeSet (by omega)
  have hnfl : (parallelPathFinsets n).filter
      (fun C : Finset (Fin 2 × Fin n) ↦
        ¬ IsFloodingCascadeSet (rectGridGraph 2 n) (C : Set (Fin 2 × Fin n))) =
      nonFloodingParallelPathFinsets n := by ext C; simp
  refine eq_sub_of_add_eq ?_
  rw [floodPolynomial_def, parallelPathPolyB_def, parallelPathPolyA_def, ← hfl, ← hnfl,
    Finset.sum_filter_add_sum_filter_not]

end ParallelPathPolynomials

section ColumnGlueHelpers

/-- The finset of nonempty subsets of `Fin 2`. -/
def neFinsetsTwo : Finset (Finset (Fin 2)) := Finset.univ.filter Finset.Nonempty

lemma sum_neFinsetsTwo :
    ∑ S ∈ neFinsetsTwo, (Polynomial.X : Polynomial ℤ) ^ S.card =
      Polynomial.X ^ 2 + 2 * Polynomial.X := by
  have heq : neFinsetsTwo = {{0}, {1}, {0, 1}} := by decide
  have h01 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have h12 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  have hc0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hc1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hc2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [heq, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, hc0, hc1, hc2]
  ring

/-- Embedding a `Fin 2` column into column `j` of `Fin 2 × Fin m`. -/
def colLiftEmb (m : ℕ) (j : Fin m) : Fin 2 ↪ Fin 2 × Fin m :=
  ⟨fun r ↦ (r, j), fun _ _ h ↦ congrArg Prod.fst h⟩

/-- Embedding `Fin 2 × Fin k` into the first `k` columns of `Fin 2 × Fin m`. -/
def prefixCastEmb {k m : ℕ} (hkm : k ≤ m) : Fin 2 × Fin k ↪ Fin 2 × Fin m :=
  ⟨fun u ↦ (u.1, Fin.castLE hkm u.2), fun _ _ h ↦
    Prod.ext (Prod.mk.inj h).1 (Fin.ext (by simpa using congrArg Fin.val (Prod.mk.inj h).2))⟩

/-- Glue a last-column slice `S` onto a `k`-column prefix `D` inside `Fin 2 × Fin m`. -/
def glueLastCol {k m : ℕ} (hkm : k < m) (S : Finset (Fin 2))
    (D : Finset (Fin 2 × Fin k)) : Finset (Fin 2 × Fin m) :=
  S.map (colLiftEmb m ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩) ∪ D.map (prefixCastEmb hkm.le)

/-- Extract the row indices belonging to column `l` of `C ⊆ Fin 2 × Fin m`. -/
def colSlice {m : ℕ} (C : Finset (Fin 2 × Fin m)) (l : ℕ) : Finset (Fin 2) :=
  Finset.univ.filter fun r : Fin 2 ↦ ∃ hl : l < m, (r, ⟨l, hl⟩) ∈ C

/-- Restrict `C ⊆ Fin 2 × Fin m` to its first `k` columns (`k ≤ m`). -/
def slicePrefix {m : ℕ} (k : ℕ) (hkm : k ≤ m)
    (C : Finset (Fin 2 × Fin m)) : Finset (Fin 2 × Fin k) :=
  Finset.univ.filter fun u : Fin 2 × Fin k ↦ (u.1, Fin.castLE hkm u.2) ∈ C

lemma mem_colSlice_of_lt {m : ℕ} {C : Finset (Fin 2 × Fin m)} {l : ℕ} (hl : l < m)
    {r : Fin 2} : r ∈ colSlice C l ↔ (r, ⟨l, hl⟩) ∈ C := by simp [colSlice, hl]

lemma mem_slicePrefix {k m : ℕ} {hkm : k ≤ m} {C : Finset (Fin 2 × Fin m)}
    {u : Fin 2 × Fin k} : u ∈ slicePrefix k hkm C ↔ (u.1, Fin.castLE hkm u.2) ∈ C := by
  simp [slicePrefix]

lemma card_glueLastCol {k m : ℕ} (hkm : k < m) (S : Finset (Fin 2))
    (D : Finset (Fin 2 × Fin k)) : (glueLastCol hkm S D).card = S.card + D.card := by
  have hdisj : Disjoint (S.map (colLiftEmb m ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩))
      (D.map (prefixCastEmb hkm.le)) := by
    rw [Finset.disjoint_left]; rintro _ hS hD
    rcases Finset.mem_map.mp hS with ⟨r, _, rfl⟩
    rcases Finset.mem_map.mp hD with ⟨u, _, hu⟩
    have hv := congrArg (fun p : Fin 2 × Fin m ↦ (p.2 : ℕ)) hu
    change (u.2 : ℕ) = m - 1 at hv; have := u.2.isLt; omega
  rw [glueLastCol, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

lemma mem_glueLastCol {k m : ℕ} (hkm : k < m) {S : Finset (Fin 2)}
    {D : Finset (Fin 2 × Fin k)} {v : Fin 2 × Fin m} :
    v ∈ glueLastCol hkm S D ↔
      ((v.2 : ℕ) = m - 1 ∧ v.1 ∈ S) ∨ ∃ hlt : (v.2 : ℕ) < k, (v.1, ⟨v.2, hlt⟩) ∈ D := by
  rw [glueLastCol, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨r, hr, heq⟩ | ⟨u, hu, heq⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Or.inl ⟨by have := congrArg Fin.val h2; dsimp [colLiftEmb] at this; omega, h1 ▸ hr⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hv : (u.2 : ℕ) = v.2 := congrArg Fin.val h2
      have heq_u : (v.1, ⟨(v.2 : ℕ), hv ▸ u.2.isLt⟩) = u := Prod.ext h1.symm (Fin.ext hv.symm)
      exact Or.inr ⟨hv ▸ u.2.isLt, heq_u.symm ▸ hu⟩
  · rintro (⟨hv2, hv1⟩ | ⟨hlt, hvD⟩)
    · exact Or.inl ⟨v.1, hv1, Prod.ext rfl (Fin.ext hv2.symm)⟩
    · exact Or.inr ⟨(v.1, ⟨v.2, hlt⟩), hvD, Prod.ext rfl (Fin.ext rfl)⟩

lemma colSlice_glueLastCol_last {k m : ℕ} (hkm : k < m) (S : Finset (Fin 2))
    (D : Finset (Fin 2 × Fin k)) : colSlice (glueLastCol hkm S D) (m - 1) = S := by
  ext r; rw [mem_colSlice_of_lt (by omega), mem_glueLastCol]; dsimp
  exact ⟨fun h ↦ h.elim And.right fun ⟨hlt, _⟩ ↦ by omega, fun hr ↦ Or.inl ⟨rfl, hr⟩⟩

lemma colSlice_glueLastCol_lt {k m : ℕ} (hkm : k < m) (S : Finset (Fin 2))
    (D : Finset (Fin 2 × Fin k)) {l : ℕ} (hl : l < k) :
    colSlice (glueLastCol hkm S D) l = colSlice D l := by
  ext r; rw [mem_colSlice_of_lt (by omega), mem_colSlice_of_lt hl, mem_glueLastCol]; dsimp
  exact ⟨fun h ↦ h.elim (fun ⟨heq, _⟩ ↦ by omega) fun ⟨_, hr⟩ ↦ hr, fun hr ↦ Or.inr ⟨hl, hr⟩⟩

lemma colSlice_glueLastCol_mid {k m : ℕ} (hkm : k < m) (S : Finset (Fin 2))
    (D : Finset (Fin 2 × Fin k)) {l : ℕ} (hge : k ≤ l) (hlt : l < m - 1) :
    colSlice (glueLastCol hkm S D) l = ∅ := by
  ext r; rw [mem_colSlice_of_lt (by omega), mem_glueLastCol]; dsimp
  simp only [Finset.notMem_empty, iff_false, not_or, not_and, not_exists]
  exact ⟨fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩

lemma slicePrefix_glueLastCol {k m : ℕ} (hkm : k < m) (S : Finset (Fin 2))
    (D : Finset (Fin 2 × Fin k)) : slicePrefix k hkm.le (glueLastCol hkm S D) = D := by
  ext ⟨r, j⟩; rw [mem_slicePrefix, mem_glueLastCol]; dsimp
  exact ⟨fun h ↦ h.elim (fun ⟨hj, _⟩ ↦ by have := j.isLt; omega) fun ⟨_, hr⟩ ↦ hr,
    fun hr ↦ Or.inr ⟨j.isLt, hr⟩⟩

lemma glueLastCol_injective {k m : ℕ} (hkm : k < m) :
    Function.Injective (fun p : Finset (Fin 2) × Finset (Fin 2 × Fin k) ↦
      glueLastCol hkm p.1 p.2) := by
  rintro ⟨S₁, D₁⟩ ⟨S₂, D₂⟩ heq
  have hS := congrArg (fun C ↦ colSlice C (m - 1)) heq
  rw [colSlice_glueLastCol_last, colSlice_glueLastCol_last] at hS
  have hD := congrArg (slicePrefix k hkm.le) heq
  rw [slicePrefix_glueLastCol, slicePrefix_glueLastCol] at hD
  exact Prod.ext hS hD

lemma glueLastCol_slice {k m : ℕ} (hkm : k < m) (C : Finset (Fin 2 × Fin m))
    (hsupp : ∀ v ∈ C, (v.2 : ℕ) < k ∨ (v.2 : ℕ) = m - 1) :
    glueLastCol hkm (colSlice C (m - 1)) (slicePrefix k hkm.le C) = C := by
  have hlt_m : m - 1 < m := by omega
  ext ⟨r, j⟩; rw [mem_glueLastCol, mem_colSlice_of_lt hlt_m]; simp only [mem_slicePrefix]
  refine ⟨?_, fun hC ↦ (hsupp (r, j) hC).elim (fun hlt ↦ Or.inr ⟨hlt, hC⟩) fun hlast ↦
    Or.inl ⟨hlast, (Prod.ext rfl (Fin.ext hlast) : (r, j) = (r, ⟨m - 1, hlt_m⟩)) ▸ hC⟩⟩
  rintro (⟨hj, hr⟩ | ⟨_, hr⟩)
  · exact (Prod.ext rfl (Fin.ext hj.symm) : (r, ⟨m - 1, hlt_m⟩) = (r, j)) ▸ hr
  · exact hr

private lemma gridCol_inter_coe_nonempty_iff {m : ℕ} (C : Finset (Fin 2 × Fin m)) (j : Fin m) :
    (gridCol 2 j ∩ (C : Set (Fin 2 × Fin m))).Nonempty ↔ (colSlice C j.1).Nonempty :=
  ⟨fun ⟨⟨r, k⟩, hk, hC⟩ ↦ by subst hk; exact ⟨r, (mem_colSlice_of_lt k.isLt).mpr hC⟩,
   fun ⟨r, hr⟩ ↦ ⟨(r, j), rfl, (mem_colSlice_of_lt j.isLt).mp hr⟩⟩

lemma mem_parallelPathFinsets_iff_colSlice {m : ℕ} {C : Finset (Fin 2 × Fin m)} :
    C ∈ parallelPathFinsets m ↔
      (1 ≤ m → (colSlice C 0).Nonempty ∧ (colSlice C (m - 1)).Nonempty) ∧
        ∀ l : ℕ, l + 1 < m → (colSlice C l).Nonempty ∨ (colSlice C (l + 1)).Nonempty := by
  rw [mem_parallelPathFinsets, hasParallelPathProperty_iff]
  refine and_congr (forall_congr' fun _ ↦ ?_) (forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_)
  · rw [gridCol_inter_coe_nonempty_iff, gridCol_inter_coe_nonempty_iff]
  · rw [Set.union_inter_distrib_right, Set.union_nonempty, gridCol_inter_coe_nonempty_iff,
      gridCol_inter_coe_nonempty_iff]

lemma mem_parallelPathFinsets_glueLastCol_succ {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin 2)} {D : Finset (Fin 2 × Fin (n + 1))} :
    glueLastCol (Nat.lt_succ_self (n + 1)) S D ∈ parallelPathFinsets (n + 2) ∧
        (colSlice (glueLastCol (Nat.lt_succ_self (n + 1)) S D) n).Nonempty ↔
      S.Nonempty ∧ D ∈ parallelPathFinsets (n + 1) := by
  have hlt1 : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
  rw [mem_parallelPathFinsets_iff_colSlice, mem_parallelPathFinsets_iff_colSlice,
    colSlice_glueLastCol_lt hlt1 S D (l := 0) (by omega),
    colSlice_glueLastCol_lt hlt1 S D (l := n) (by omega),
    colSlice_glueLastCol_last hlt1 S D]
  constructor
  · rintro ⟨⟨hb, hcon⟩, hDn⟩
    obtain ⟨hD0, hS⟩ := hb (by omega)
    refine ⟨hS, fun _ ↦ ⟨hD0, hDn⟩, fun l hl ↦ ?_⟩
    rw [← colSlice_glueLastCol_lt hlt1 S D (by omega), ← colSlice_glueLastCol_lt hlt1 S D hl]
    exact hcon l (by omega)
  · rintro ⟨hS, hb, hcon⟩
    obtain ⟨hD0, hDn⟩ := hb (by omega)
    refine ⟨⟨fun _ ↦ ⟨hD0, hS⟩, fun l hl ↦ ?_⟩, hDn⟩
    by_cases hl1 : l + 1 < n + 1
    · rw [colSlice_glueLastCol_lt hlt1 S D (by omega), colSlice_glueLastCol_lt hlt1 S D hl1]
      exact hcon l hl1
    · have heq : l + 1 = n + 2 - 1 := by omega
      rw [heq, colSlice_glueLastCol_last]; exact Or.inr hS

lemma mem_parallelPathFinsets_glueLastCol_skip {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin 2)} {D : Finset (Fin 2 × Fin n)} :
    glueLastCol (by omega : n < n + 2) S D ∈ parallelPathFinsets (n + 2) ∧
        ¬ (colSlice (glueLastCol (by omega : n < n + 2) S D) n).Nonempty ↔
      S.Nonempty ∧ D ∈ parallelPathFinsets n := by
  have hlt2 : n < n + 2 := by omega
  have hcn1 := colSlice_glueLastCol_lt hlt2 S D (by omega : n - 1 < n)
  have hcn := colSlice_glueLastCol_mid hlt2 S D le_rfl (by omega : n < n + 2 - 1)
  rw [mem_parallelPathFinsets_iff_colSlice, mem_parallelPathFinsets_iff_colSlice,
    colSlice_glueLastCol_lt hlt2 S D hn, hcn, colSlice_glueLastCol_last hlt2 S D]
  constructor
  · rintro ⟨⟨hb, hcon⟩, _⟩
    obtain ⟨hD0, hS⟩ := hb (by omega)
    have hDn1 : (colSlice D (n - 1)).Nonempty := by
      have hc := hcon (n - 1) (by omega)
      have heq : n - 1 + 1 = n := by omega
      rw [hcn1, heq, hcn] at hc
      exact hc.resolve_right Finset.not_nonempty_empty
    refine ⟨hS, fun _ ↦ ⟨hD0, hDn1⟩, fun l hl ↦ ?_⟩
    rw [← colSlice_glueLastCol_lt hlt2 S D (by omega), ← colSlice_glueLastCol_lt hlt2 S D hl]
    exact hcon l (by omega)
  · rintro ⟨hS, hb, hcon⟩
    obtain ⟨hD0, hDn1⟩ := hb hn
    refine ⟨⟨fun _ ↦ ⟨hD0, hS⟩, fun l hl ↦ ?_⟩, Finset.not_nonempty_empty⟩
    by_cases hl1 : l + 1 < n
    · rw [colSlice_glueLastCol_lt hlt2 S D (by omega), colSlice_glueLastCol_lt hlt2 S D hl1]
      exact hcon l hl1
    · by_cases hl2 : l + 1 = n
      · have heq : l = n - 1 := by omega
        rw [heq, hcn1]; exact Or.inl hDn1
      · have heq : l + 1 = n + 2 - 1 := by omega
        rw [heq, colSlice_glueLastCol_last]; exact Or.inr hS

end ColumnGlueHelpers

section RecurrenceA

/-- Base value $A_1(x) = x^2 + 2x$ of `parallelPathPolyA`. -/
@[simp] theorem parallelPathPolyA_one :
    parallelPathPolyA 1 = Polynomial.X ^ 2 + 2 * Polynomial.X := by
  have himg : parallelPathFinsets 1 =
      neFinsetsTwo.image (fun S ↦ glueLastCol zero_lt_one S ∅) := by
    ext C; simp only [Finset.mem_image, neFinsetsTwo, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hC
      refine ⟨colSlice C 0, ((mem_parallelPathFinsets_iff_colSlice.mp hC).1 le_rfl).1, ?_⟩
      have hemp : slicePrefix 0 (Nat.zero_le 1) C = ∅ := Finset.eq_empty_of_isEmpty _
      simpa [hemp] using glueLastCol_slice zero_lt_one C fun v _ ↦
        Or.inr (by have := v.2.isLt; omega)
    · rintro ⟨S, hS, rfl⟩
      refine mem_parallelPathFinsets_iff_colSlice.mpr ⟨fun _ ↦ ?_, fun _ hl ↦ by omega⟩
      have hc : colSlice (glueLastCol zero_lt_one S ∅) 0 = S :=
        colSlice_glueLastCol_last zero_lt_one S ∅
      exact ⟨by rwa [hc], by rwa [hc]⟩
  have hinj : Function.Injective (fun S : Finset (Fin 2) ↦ glueLastCol zero_lt_one S ∅) :=
    fun _ _ h ↦ (Prod.mk.inj (glueLastCol_injective zero_lt_one h)).1
  rw [parallelPathPolyA_def, himg, Finset.sum_image fun _ _ _ _ h ↦ hinj h, ← sum_neFinsetsTwo]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [card_glueLastCol, Finset.card_empty, add_zero]

/-- Base value $A_2(x) = (x^2 + 2x)^2$ of `parallelPathPolyA`. -/
@[simp] theorem parallelPathPolyA_two :
    parallelPathPolyA 2 = (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ 2 := by
  have himg : parallelPathFinsets 2 =
      (neFinsetsTwo ×ˢ parallelPathFinsets 1).image
        (fun p ↦ glueLastCol one_lt_two p.1 p.2) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_product, neFinsetsTwo, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · intro hC
      have hglue := glueLastCol_slice one_lt_two C fun v _ ↦ by have := v.2.isLt; omega
      obtain ⟨h0, h1⟩ := (mem_parallelPathFinsets_iff_colSlice.mp hC).1 (by omega)
      refine ⟨colSlice C 1, slicePrefix 1 one_lt_two.le C, ⟨h1, ?_⟩, hglue⟩
      refine mem_parallelPathFinsets_iff_colSlice.mpr ⟨fun _ ↦ ?_, fun _ hl ↦ by omega⟩
      have hc0 : colSlice (slicePrefix 1 one_lt_two.le C) 0 = colSlice C 0 := by
        ext r; rw [mem_colSlice_of_lt zero_lt_one, mem_colSlice_of_lt zero_lt_two, mem_slicePrefix]
        rfl
      exact ⟨by rwa [hc0], by rwa [hc0]⟩
    · rintro ⟨S, D, ⟨hS, hD⟩, rfl⟩
      have hD0 := ((mem_parallelPathFinsets_iff_colSlice.mp hD).1 le_rfl).1
      have hc0 := colSlice_glueLastCol_lt one_lt_two S D zero_lt_one
      have hc1 := colSlice_glueLastCol_last one_lt_two S D
      refine mem_parallelPathFinsets_iff_colSlice.mpr ⟨fun _ ↦ ⟨by rwa [hc0], by rwa [hc1]⟩,
        fun l hl ↦ ?_⟩
      have hl0 : l = 0 := by omega
      subst hl0; exact Or.inl (by rwa [hc0])
  calc parallelPathPolyA 2
      = (∑ S ∈ neFinsetsTwo, Polynomial.X ^ S.card) * parallelPathPolyA 1 := by
          rw [parallelPathPolyA_def, parallelPathPolyA_def, himg,
            Finset.sum_image fun _ _ _ _ h ↦ glueLastCol_injective one_lt_two h,
            Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun ⟨S, D⟩ _ ↦ by rw [card_glueLastCol, pow_add]
    _ = (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ 2 := by
          rw [sum_neFinsetsTwo, parallelPathPolyA_one, ← sq]

/-- Recurrence $A_{n + 2}(x) = (x^2 + 2x)(A_{n + 1}(x) + A_n(x))$ for `1 ≤ n`. -/
theorem parallelPathPolyA_add_two {n : ℕ} (hn : 1 ≤ n) :
    parallelPathPolyA (n + 2) =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) *
        (parallelPathPolyA (n + 1) + parallelPathPolyA n) := by
  classical
  let P := parallelPathFinsets (n + 2)
  let P₁ := P.filter fun C ↦ (colSlice C n).Nonempty
  let P₂ := P.filter fun C ↦ ¬ (colSlice C n).Nonempty
  have hlt1 : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
  have hlt2 : n < n + 2 := by omega
  have himg1 : P₁ = (neFinsetsTwo ×ˢ parallelPathFinsets (n + 1)).image
      (fun p ↦ glueLastCol hlt1 p.1 p.2) := by
    ext C
    simp only [P₁, P, Finset.mem_filter, Finset.mem_image, Finset.mem_product, neFinsetsTwo,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · intro hC
      have hglue := glueLastCol_slice hlt1 C fun v _ ↦ by have := v.2.isLt; omega
      rw [← hglue] at hC
      exact ⟨colSlice C (n + 1), slicePrefix (n + 1) hlt1.le C,
        (mem_parallelPathFinsets_glueLastCol_succ hn).mp hC, hglue⟩
    · rintro ⟨S, D, hSD, rfl⟩
      exact (mem_parallelPathFinsets_glueLastCol_succ hn).mpr hSD
  have himg2 : P₂ = (neFinsetsTwo ×ˢ parallelPathFinsets n).image
      (fun p ↦ glueLastCol hlt2 p.1 p.2) := by
    ext C
    simp only [P₂, P, Finset.mem_filter, Finset.mem_image, Finset.mem_product, neFinsetsTwo,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · intro hC
      have hglue : glueLastCol hlt2 (colSlice C (n + 1)) (slicePrefix n hlt2.le C) = C :=
        glueLastCol_slice hlt2 C fun v hv ↦ by
          have := v.2.isLt
          have hvne : (v.2 : ℕ) ≠ n := fun h ↦ hC.2 ⟨v.1, (mem_colSlice_of_lt hlt2).mpr
            ((Prod.ext rfl (Fin.ext h) : v = (v.1, ⟨n, hlt2⟩)) ▸ hv)⟩
          omega
      rw [← hglue] at hC
      exact ⟨colSlice C (n + 1), slicePrefix n hlt2.le C,
        (mem_parallelPathFinsets_glueLastCol_skip hn).mp hC, hglue⟩
    · rintro ⟨S, D, hSD, rfl⟩
      exact (mem_parallelPathFinsets_glueLastCol_skip hn).mpr hSD
  have hsum1 : ∑ C ∈ P₁, (Polynomial.X : Polynomial ℤ) ^ C.card =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) * parallelPathPolyA (n + 1) := by
    rw [himg1, Finset.sum_image fun _ _ _ _ h ↦ glueLastCol_injective hlt1 h,
      ← sum_neFinsetsTwo, parallelPathPolyA_def, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun ⟨S, D⟩ _ ↦ by rw [card_glueLastCol, pow_add]
  have hsum2 : ∑ C ∈ P₂, (Polynomial.X : Polynomial ℤ) ^ C.card =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) * parallelPathPolyA n := by
    rw [himg2, Finset.sum_image fun _ _ _ _ h ↦ glueLastCol_injective hlt2 h,
      ← sum_neFinsetsTwo, parallelPathPolyA_def, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun ⟨S, D⟩ _ ↦ by rw [card_glueLastCol, pow_add]
  rw [parallelPathPolyA_def,
    ← Finset.sum_filter_add_sum_filter_not P (fun C ↦ (colSlice C n).Nonempty), mul_add]
  exact congrArg₂ (· + ·) hsum1 hsum2

/-- Subtraction-indexed recurrence $A_n(x) = (x^2 + 2x)(A_{n - 1}(x) + A_{n - 2}(x))$ for
`3 ≤ n`. -/
theorem parallelPathPolyA_rec {n : ℕ} (hn : 3 ≤ n) :
    parallelPathPolyA n =
      (Polynomial.X ^ 2 + 2 * Polynomial.X) *
        (parallelPathPolyA (n - 1) + parallelPathPolyA (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact parallelPathPolyA_add_two (n := k + 1) (by omega)

end RecurrenceA

end Papers.arxiv_2504_04233
