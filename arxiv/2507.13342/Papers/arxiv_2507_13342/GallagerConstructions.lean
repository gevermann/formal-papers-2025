module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExpanderCode
public import PaperLib.InformationTheory.Coding.GallagerEnsemble
public import PaperLib.InformationTheory.Coding.GallagerExpansion
public import PaperLib.InformationTheory.Coding.GallagerRank

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff

/-!
# Gallager Expander Code Constructions, Rank Concentration, and Unique-Neighbor Expansion

Formalization of Appendix C.1 (`app:constructions`, Gallager codes) of Placke et al.,
"Expansion creates spin-glass order in finite-connectivity models: a rigorous and intuitive
approach from the theory of LDPC codes" (`arXiv:2507.13342v1`), including compiling
counterexamples and sharp repairs for the two Appendix C.1 statement discrepancies, proved under
standard Lean axioms.

## Main declarations

- **Gallager rank concentration and even-degree repair**: `balanced_logical_bits_eq_real`,
  `lem_gallager_no_redundancies_odd_nat`, `lem_gallager_no_redundancies_odd`,
  `lem_gallager_no_redundancies_even_repaired_nat`, `lem_gallager_no_redundancies_even_repaired`,
  `errata_gallager_even_k_des_ge`, `errata_gallager_even_k_des_impossible`,
  `errata_gallager_even_k_des_not_tendsto`, `errata_gallager_even_k_des_not_tendsto_two_four`.
- **Gallager unique-neighbor expansion and failure-exponent repair**:
  `uniqueNeighborExpander_biadjMatrix_isCodeExpanding`, `thm_gallagerexp_repaired`,
  `errata_gallagerexp_exponent_false`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- `\label{lem:gallager_no_redundancies}`: `balanced_logical_bits_eq_real`,
  `lem_gallager_no_redundancies_odd_nat`, `lem_gallager_no_redundancies_odd`,
  `lem_gallager_no_redundancies_even_repaired_nat`, `lem_gallager_no_redundancies_even_repaired`,
  `errata_gallager_even_k_des_ge`, `errata_gallager_even_k_des_impossible`,
  `errata_gallager_even_k_des_not_tendsto`, `errata_gallager_even_k_des_not_tendsto_two_four`.
- `\label{def:UNexpander}` and `\label{thm:gallagerexp}`:
  `uniqueNeighborExpander_biadjMatrix_isCodeExpanding`, `thm_gallagerexp_repaired`,
  `errata_gallagerexp_exponent_false`.

## Formalization Notes

Two statement discrepancies in Appendix C.1 (`lem:gallager_no_redundancies` even-degree sign and
`thm:gallagerexp` failure-probability exponent) are proved false as printed via compiling
counterexamples and accompanied by sharp repaired theorems; see `Papers/arxiv-2507.13342/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Function Filter
open scoped Matrix Topology Nat

/-! ### 1. Gallager Code Rank Concentration and Even-Degree Erratum -/

section GallagerRank

open InformationTheory.GallagerEnsemble

private lemma balanced_le {n m w_bit w_check : ℕ}
    (h : n * w_bit = m * w_check) (hlt : w_bit < w_check) : m ≤ n := by
  have hmul : m * w_check ≤ n * w_check := by rw [← h]; exact Nat.mul_le_mul_left n hlt.le
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- For balanced `(n, m)` satisfying `n * w_bit = m * w_check` with `w_bit < w_check`, the nominal
logical bit count `n - m` equals `n * (1 - w_bit / w_check)` in `ℝ`. -/
theorem balanced_logical_bits_eq_real {n m w_bit w_check : ℕ}
    (h : n * w_bit = m * w_check) (hlt : w_bit < w_check) :
    ((n - m : ℕ) : ℝ) = (n : ℝ) * (1 - (w_bit : ℝ) / (w_check : ℝ)) := by
  have hwc_ne : (w_check : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hbal : (n : ℝ) * (w_bit : ℝ) = (m : ℝ) * (w_check : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (balanced_le h hlt)]; field_simp [hwc_ne]; linarith

/-- **Gallager Rank Concentration (odd `w_bit`, `ℕ` form)**: for odd `w_bit ≥ 3` and
`w_bit < w_check`, `n_k - rank H = n_k - m_k` with probability tending to `1`. -/
theorem lem_gallager_no_redundancies_odd_nat {w_bit w_check : ℕ}
    (hodd : Odd w_bit) (hw : 3 ≤ w_bit) (hlt : w_bit < w_check) :
    Tendsto
      (fun k : ℕ ↦
        prob (fun π : Equiv.Perm (Fin (k * (w_check / Nat.gcd w_bit w_check) * w_bit)) ↦
          k * (w_check / Nat.gcd w_bit w_check) -
              (parityCheckMatrix (scaledBalance w_bit w_check k) π).rank =
            k * (w_check / Nat.gcd w_bit w_check) - k * (w_bit / Nat.gcd w_bit w_check)))
      atTop (𝓝 1) := by
  refine (tendsto_prob_rank_eq_of_odd hodd hw hlt).congr fun k ↦ ?_
  congr 1; funext π
  have hmn := balanced_le (scaledBalance w_bit w_check k) hlt
  have hrle : (parityCheckMatrix (scaledBalance w_bit w_check k) π).rank ≤
      k * (w_bit / Nat.gcd w_bit w_check) := by
    simpa [Fintype.card_fin] using
      Matrix.rank_le_height (parityCheckMatrix (scaledBalance w_bit w_check k) π)
  exact propext ⟨fun hEq ↦ by rw [hEq], fun hSub ↦ by omega⟩

/-- **Gallager Rank Concentration (odd `w_bit`)**: for odd `w_bit ≥ 3` and `w_bit < w_check`,
`n_k - rank H` equals `n_k * (1 - w_bit / w_check)` in `ℝ` with probability tending to `1`. -/
theorem lem_gallager_no_redundancies_odd {w_bit w_check : ℕ}
    (hodd : Odd w_bit) (hw : 3 ≤ w_bit) (hlt : w_bit < w_check) :
    Tendsto
      (fun k : ℕ ↦
        prob (fun π : Equiv.Perm (Fin (k * (w_check / Nat.gcd w_bit w_check) * w_bit)) ↦
          ((k * (w_check / Nat.gcd w_bit w_check) -
              (parityCheckMatrix (scaledBalance w_bit w_check k) π).rank : ℕ) : ℝ) =
            ((k * (w_check / Nat.gcd w_bit w_check) : ℕ) : ℝ) *
              (1 - (w_bit : ℝ) / (w_check : ℝ))))
      atTop (𝓝 1) := by
  refine (lem_gallager_no_redundancies_odd_nat hodd hw hlt).congr fun k ↦ ?_
  congr 1; funext π
  rw [← balanced_logical_bits_eq_real (scaledBalance w_bit w_check k) hlt]
  exact propext Nat.cast_inj.symm

/-- **Repaired Gallager Rank Concentration (even `w_bit`, `ℕ` form)**: for even `w_bit ≥ 2` and
`w_bit < w_check`, `n_k - rank H = n_k - m_k + 1` with probability tending to `1`. -/
theorem lem_gallager_no_redundancies_even_repaired_nat {w_bit w_check : ℕ}
    (heven : Even w_bit) (hw : 2 ≤ w_bit) (hlt : w_bit < w_check) :
    Tendsto
      (fun k : ℕ ↦
        prob (fun π : Equiv.Perm (Fin (k * (w_check / Nat.gcd w_bit w_check) * w_bit)) ↦
          k * (w_check / Nat.gcd w_bit w_check) -
              (parityCheckMatrix (scaledBalance w_bit w_check k) π).rank =
            k * (w_check / Nat.gcd w_bit w_check) - k * (w_bit / Nat.gcd w_bit w_check) + 1))
      atTop (𝓝 1) := by
  refine (tendsto_prob_rank_eq_sub_one_of_even heven hw hlt).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  congr 1; funext π
  have hm_pos : 0 < k * (w_bit / Nat.gcd w_bit w_check) :=
    Nat.mul_pos hk (Nat.div_pos (Nat.gcd_le_left w_check (by omega))
      (Nat.gcd_pos_of_pos_left w_check (by omega)))
  have hmn := balanced_le (scaledBalance w_bit w_check k) hlt
  have hrle := rank_parityCheckMatrix_le_sub_one_of_even (scaledBalance w_bit w_check k) π
    heven hm_pos
  exact propext ⟨fun hEq ↦ by omega, fun hSub ↦ by omega⟩

/-- **Repaired Gallager Rank Concentration (even `w_bit`)**: for even `w_bit ≥ 2` and
`w_bit < w_check`, `n_k - rank H` equals the repaired `k_des = n_k * (1 - w_bit / w_check) + 1`
in `ℝ` with probability tending to `1`. -/
theorem lem_gallager_no_redundancies_even_repaired {w_bit w_check : ℕ}
    (heven : Even w_bit) (hw : 2 ≤ w_bit) (hlt : w_bit < w_check) :
    Tendsto
      (fun k : ℕ ↦
        prob (fun π : Equiv.Perm (Fin (k * (w_check / Nat.gcd w_bit w_check) * w_bit)) ↦
          ((k * (w_check / Nat.gcd w_bit w_check) -
              (parityCheckMatrix (scaledBalance w_bit w_check k) π).rank : ℕ) : ℝ) =
            ((k * (w_check / Nat.gcd w_bit w_check) : ℕ) : ℝ) *
              (1 - (w_bit : ℝ) / (w_check : ℝ)) + 1))
      atTop (𝓝 1) := by
  refine (lem_gallager_no_redundancies_even_repaired_nat heven hw hlt).congr fun k ↦ ?_
  congr 1; funext π
  rw [← balanced_logical_bits_eq_real (scaledBalance w_bit w_check k) hlt]
  exact propext ⟨fun hEq ↦ by exact_mod_cast hEq, fun hR ↦ by exact_mod_cast hR⟩

/-- Deterministic lower bound for even `w_bit ≥ 2`: every balanced parity-check matrix in the
`(w_bit, w_check)` Gallager ensemble with `0 < n` has at least `n * (1 - w_bit / w_check) + 1`
logical bits (because the all-ones vector lies in its left kernel). -/
theorem errata_gallager_even_k_des_ge {n m w_bit w_check : ℕ}
    (heven : Even w_bit) (hw : 2 ≤ w_bit) (hlt : w_bit < w_check)
    (h : n * w_bit = m * w_check) (hn : 0 < n) (π : Equiv.Perm (Fin (n * w_bit))) :
    (n : ℝ) * (1 - (w_bit : ℝ) / (w_check : ℝ)) + 1 ≤
      ((n - (parityCheckMatrix h π).rank : ℕ) : ℝ) := by
  have hm_pos : 0 < m :=
    Nat.pos_of_mul_pos_right (by rw [← h]; exact Nat.mul_pos hn (by omega))
  have hmn := balanced_le h hlt
  have hrle := rank_parityCheckMatrix_le_sub_one_of_even h π heven hm_pos
  rw [← balanced_logical_bits_eq_real h hlt]
  exact_mod_cast (by omega : n - m + 1 ≤ n - (parityCheckMatrix h π).rank)

/-- **Compiling Counterexample for Even-Degree `k_des` Discrepancy**: for every even `w_bit ≥ 2`,
`w_bit < w_check`, and balanced `(n, m)` with `0 < n`, no matching achieves the printed
`n * (1 - w_bit / w_check) - 1`, so the event has probability `0`. -/
theorem errata_gallager_even_k_des_impossible {n m w_bit w_check : ℕ}
    (heven : Even w_bit) (hw : 2 ≤ w_bit) (hlt : w_bit < w_check)
    (h : n * w_bit = m * w_check) (hn : 0 < n) :
    (∀ π : Equiv.Perm (Fin (n * w_bit)),
      ((n - (parityCheckMatrix h π).rank : ℕ) : ℝ) ≠
        (n : ℝ) * (1 - (w_bit : ℝ) / (w_check : ℝ)) - 1) ∧
    prob (fun π : Equiv.Perm (Fin (n * w_bit)) ↦
      ((n - (parityCheckMatrix h π).rank : ℕ) : ℝ) =
        (n : ℝ) * (1 - (w_bit : ℝ) / (w_check : ℝ)) - 1) = 0 := by
  have hne : ∀ π : Equiv.Perm (Fin (n * w_bit)),
      ((n - (parityCheckMatrix h π).rank : ℕ) : ℝ) ≠
        (n : ℝ) * (1 - (w_bit : ℝ) / (w_check : ℝ)) - 1 := fun π ↦ by
    linarith [errata_gallager_even_k_des_ge heven hw hlt h hn π]
  refine ⟨hne, ?_⟩
  classical
  rw [prob_def, Finset.filter_eq_empty_iff.mpr fun π _ ↦ hne π, Finset.card_empty, Nat.cast_zero,
    zero_div]

/-- For every even `w_bit ≥ 2` and `w_bit < w_check`, the probability of the printed even-degree
event `k = n * (1 - w_bit / w_check) - 1` is identically `0` for all `k` and does not converge
to `1`. -/
theorem errata_gallager_even_k_des_not_tendsto {w_bit w_check : ℕ}
    (heven : Even w_bit) (hw : 2 ≤ w_bit) (hlt : w_bit < w_check) :
    ¬ Tendsto
      (fun k : ℕ ↦
        prob (fun π : Equiv.Perm (Fin (k * (w_check / Nat.gcd w_bit w_check) * w_bit)) ↦
          ((k * (w_check / Nat.gcd w_bit w_check) -
              (parityCheckMatrix (scaledBalance w_bit w_check k) π).rank : ℕ) : ℝ) =
            ((k * (w_check / Nat.gcd w_bit w_check) : ℕ) : ℝ) *
              (1 - (w_bit : ℝ) / (w_check : ℝ)) - 1))
      atTop (𝓝 1) := by
  intro htend
  have hzero : ∀ k : ℕ,
      prob (fun π : Equiv.Perm (Fin (k * (w_check / Nat.gcd w_bit w_check) * w_bit)) ↦
        ((k * (w_check / Nat.gcd w_bit w_check) -
            (parityCheckMatrix (scaledBalance w_bit w_check k) π).rank : ℕ) : ℝ) =
          ((k * (w_check / Nat.gcd w_bit w_check) : ℕ) : ℝ) *
            (1 - (w_bit : ℝ) / (w_check : ℝ)) - 1) = 0 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · classical
      rw [prob_def, Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by norm_num, Finset.card_empty,
        Nat.cast_zero, zero_div]
    · have hn_pos : 0 < k * (w_check / Nat.gcd w_bit w_check) :=
        Nat.mul_pos hk (Nat.div_pos (Nat.gcd_le_right w_bit (by omega))
          (Nat.gcd_pos_of_pos_left w_check (by omega)))
      exact (errata_gallager_even_k_des_impossible heven hw hlt
        (scaledBalance w_bit w_check k) hn_pos).2
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (htend.congr hzero))

/-- Concrete specialization of `errata_gallager_even_k_des_not_tendsto` to `(w_bit, w_check) =
(2, 4)`. -/
theorem errata_gallager_even_k_des_not_tendsto_two_four :
    ¬ Tendsto
      (fun k : ℕ ↦
        prob (fun π : Equiv.Perm (Fin (k * (4 / Nat.gcd 2 4) * 2)) ↦
          ((k * (4 / Nat.gcd 2 4) -
              (parityCheckMatrix (scaledBalance 2 4 k) π).rank : ℕ) : ℝ) =
            ((k * (4 / Nat.gcd 2 4) : ℕ) : ℝ) * (1 - (2 : ℝ) / (4 : ℝ)) - 1))
      atTop (𝓝 1) :=
  errata_gallager_even_k_des_not_tendsto ⟨1, rfl⟩ (by decide) (by decide)

end GallagerRank

/-! ### 2. Gallager Unique-Neighbor Expansion and Exponent Erratum -/

section GallagerExpansion

open InformationTheory.GallagerEnsemble

/-- Every `(δ, γ)`-unique-neighbor-expanding bipartite graph yields a `(δ, γ)`-code-expanding
binary biadjacency parity-check matrix. -/
theorem uniqueNeighborExpander_biadjMatrix_isCodeExpanding {L R : Type*} [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {δ γ : ℝ} (h : G.IsUniqueNeighborExpander δ γ) :
    G.biadjMatrix.IsCodeExpanding δ γ :=
  h.isCodeExpanding_biadjMatrix

/-- **Repaired Gallager Unique-Neighbor Expansion Theorem**: for `3 ≤ ℓ < r` and
`0 < η < 1 - 2 / ℓ`, there exist `δ ∈ (0, 1 / (η * r))` and `C > 0` such that a uniform matching
is a `(δ, η * ℓ)`-unique-neighbor expander with probability at least
`1 - C * n ^ (-((1 - η) / 2) * ℓ + 1)`. -/
theorem thm_gallagerexp_repaired {ℓ r : ℕ} (hℓ : 3 ≤ ℓ) (hℓr : ℓ < r)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 - 2 / (ℓ : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / (η * (r : ℝ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (h : n * ℓ = m * r), 1 ≤ n →
        1 - C * (n : ℝ) ^ (-((1 - η) / 2) * (ℓ : ℝ) + 1) ≤
          prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
            IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ))) := by
  obtain ⟨δ, hδ0, hδ1, C, hC0, hbd⟩ :=
    exists_delta_prob_uniqueNeighborExpander hℓ hℓr hη0 hη1
  refine ⟨δ, hδ0, hδ1, C, hC0, fun {n m} h hn ↦ ?_⟩
  have hfail := hbd h hn
  have hexp : -(((1 - η) / 2) * (ℓ : ℝ) - 1) = -((1 - η) / 2) * (ℓ : ℝ) + 1 := by ring
  rw [hexp, prob_compl] at hfail; linarith

/-! #### Bonferroni Lower Bound for the `(3, 4)` Configuration-Model Exponent Counterexample -/

private lemma finset_bonferroni {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (A : ι → Finset α) :
    (∑ i ∈ s, (#(A i) : ℝ)) - ∑ i ∈ s, ∑ j ∈ s.erase i, (#(A i ∩ A j) : ℝ) ≤
      (#(s.biUnion A) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : ((insert a s).biUnion A) = A a ∪ s.biUnion A := by ext x; simp
    have hcard_u : (#(A a ∪ s.biUnion A) : ℝ) + (#(A a ∩ s.biUnion A) : ℝ) =
        (#(A a) : ℝ) + (#(s.biUnion A) : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter (A a) (s.biUnion A)
    have hinter_le : (#(A a ∩ s.biUnion A) : ℝ) ≤ ∑ j ∈ s, (#(A a ∩ A j) : ℝ) := by
      have hsub : A a ∩ s.biUnion A ⊆ s.biUnion fun j ↦ A a ∩ A j := fun x hx ↦ by
        obtain ⟨hxa, hxs⟩ := Finset.mem_inter.mp hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxs
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hxa, hxj⟩⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum2 : ∑ i ∈ insert a s, ∑ j ∈ (insert a s).erase i, (#(A i ∩ A j) : ℝ) =
        (∑ j ∈ s, (#(A a ∩ A j) : ℝ)) +
          ∑ i ∈ s, ((#(A i ∩ A a) : ℝ) + ∑ j ∈ s.erase i, (#(A i ∩ A j) : ℝ)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm,
        Finset.sum_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    have hnn : 0 ≤ ∑ i ∈ s, (#(A i ∩ A a) : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [hunion, Finset.sum_insert ha, hsum2, Finset.sum_add_distrib]; linarith

private lemma prob_bonferroni {N : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Equiv.Perm (Fin N) → Prop) :
    (∑ i ∈ s, prob (P i)) - ∑ i ∈ s, ∑ j ∈ s.erase i, prob (fun π ↦ P i π ∧ P j π) ≤
      prob (fun π ↦ ∃ i ∈ s, P i π) := by
  classical
  let A : ι → Finset (Equiv.Perm (Fin N)) := fun i ↦ Finset.univ.filter (P i)
  have hunion : s.biUnion A = Finset.univ.filter (fun π ↦ ∃ i ∈ s, P i π) := by ext π; simp [A]
  have hinter : ∀ i j, A i ∩ A j = Finset.univ.filter (fun π ↦ P i π ∧ P j π) := fun i j ↦ by
    ext π; simp [A]
  have h1 : ∑ i ∈ s, prob (P i) = (∑ i ∈ s, (#(A i) : ℝ)) / Fintype.card (Equiv.Perm (Fin N)) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ prob_def (P i)
  have h2 : ∑ i ∈ s, ∑ j ∈ s.erase i, prob (fun π ↦ P i π ∧ P j π) =
      (∑ i ∈ s, ∑ j ∈ s.erase i, (#(A i ∩ A j) : ℝ)) / Fintype.card (Equiv.Perm (Fin N)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by rw [prob_def, hinter i j]
  rw [h1, h2, ← sub_div, prob_def, ← hunion]
  exact div_le_div_of_nonneg_right (finset_bonferroni s A) (Nat.cast_nonneg _)

private lemma card_perm_restrict_eq {N : ℕ} {ι : Type*} [Fintype ι] {a b : ι → Fin N}
    (ha : Injective a) (hb : Injective b) :
    #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ ∀ i : ι, π (a i) = b i) =
      (N - Fintype.card ι)! := by
  classical
  let A : Finset (Fin N) := Finset.univ.image a
  let B : Finset (Fin N) := Finset.univ.image b
  have hcA : Fintype.card {x : Fin N // x ∈ A} = Fintype.card ι := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ ha, Finset.card_univ]
  have hcB : Fintype.card {y : Fin N // y ∈ B} = Fintype.card ι := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ hb, Finset.card_univ]
  have hcAc : Fintype.card {x : Fin N // x ∉ A} = N - Fintype.card ι := by
    have h := Fintype.card_subtype_compl (fun x : Fin N ↦ x ∈ A); rwa [Fintype.card_fin, hcA] at h
  have hcBc : Fintype.card {y : Fin N // y ∉ B} = N - Fintype.card ι := by
    have h := Fintype.card_subtype_compl (fun y : Fin N ↦ y ∈ B); rwa [Fintype.card_fin, hcB] at h
  let mkE {f : ι → Fin N} (hf : Injective f) : ι ≃ {x : Fin N // x ∈ Finset.univ.image f} :=
    Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
  let eAB : {x : Fin N // x ∈ A} ≃ {y : Fin N // y ∈ B} := (mkE ha).symm.trans (mkE hb)
  have heAB : ∀ i : ι, (eAB ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩).1 = b i :=
    fun i ↦ by
      change (mkE hb ((mkE ha).symm (mkE ha i))).1 = b i
      rw [(mkE ha).symm_apply_apply]; rfl
  let T := {x : Fin N // x ∉ A} ≃ {y : Fin N // y ∉ B}
  have hcardT : Fintype.card T = (N - Fintype.card ι)! := by
    have e0 := Fintype.equivOfCardEq (hcAc.trans hcBc.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e0.symm), Fintype.card_perm, hcAc]
  rw [← hcardT, ← Finset.card_univ]
  refine (Finset.card_bij (fun (e₂ : T) _ ↦ (Equiv.sumCompl (· ∈ A)).symm.trans
      ((Equiv.sumCongr eAB e₂).trans (Equiv.sumCompl (· ∈ B)))) ?_ ?_ ?_).symm
  · intro e₂ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    have hm : a i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact heAB i
  · intro e₂ _ f₂ _ hEq
    exact Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      simpa [Equiv.sumCompl_symm_apply_of_neg hx] using Equiv.congr_fun hEq x
  · intro π hπ
    have hspec : ∀ i : ι, π (a i) = b i := (Finset.mem_filter.mp hπ).2
    have hmem : ∀ x : Fin N, π x ∈ B ↔ x ∈ A := fun x ↦
      ⟨fun hxB ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxB
        rw [π.injective (hi.symm.trans (hspec i).symm)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i),
       fun hxA ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
        rw [hspec i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let e₂ : T :=
      { toFun := fun x ↦ ⟨π x.1, fun hB ↦ x.2 ((hmem x.1).mp hB)⟩
        invFun := fun y ↦ ⟨π.symm y.1, fun hA ↦ y.2 (by simpa using (hmem (π.symm y.1)).mpr hA)⟩
        left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
    refine ⟨e₂, Finset.mem_univ _, Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact (heAB i).trans (hspec i).symm
    · simp [e₂, Equiv.sumCompl_symm_apply_of_neg hx]

private lemma factorial_mul_prod_desc {N d : ℕ} (hd : d ≤ N) :
    (N - d)! * ∏ i ∈ Finset.range d, (N - i) = N ! := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsub : N - d = N - (d + 1) + 1 := by omega
    have hfact : (N - (d + 1))! * (N - d) = (N - d)! := by
      conv_rhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub, mul_comm]
    rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range d, (N - i)), ← mul_assoc, hfact]
    exact ih (by omega)

private lemma factorial_le_sub_mul_pow {N d : ℕ} (hd : d ≤ N) : N ! ≤ (N - d)! * N ^ d := by
  rw [← factorial_mul_prod_desc hd]
  refine Nat.mul_le_mul_left _ ?_
  calc ∏ i ∈ Finset.range d, (N - i)
      ≤ ∏ _i ∈ Finset.range d, N := Finset.prod_le_prod fun _ _ ↦ Nat.sub_le N _
    _ = N ^ d := by simp

private lemma sub_mul_pow_le_factorial {N d : ℕ} (hd : d ≤ N) :
    (N - d)! * (N - d) ^ d ≤ N ! := by
  rw [← factorial_mul_prod_desc hd]
  refine Nat.mul_le_mul_left _ ?_
  calc (N - d) ^ d = ∏ _i ∈ Finset.range d, (N - d) := by simp
    _ ≤ ∏ i ∈ Finset.range d, (N - i) :=
        Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega

private lemma prob_image_le_six_div {k c : ℕ} (hk : 2 ≤ k) {ι : Type*} [Fintype ι]
    {a : ι → Fin (k * 4 * 3)} (ha : Injective a) (hd : Fintype.card ι ≤ 12)
    (hpow : c + 6 = Fintype.card ι)
    (hconst : (3 : ℝ) ^ c * (4 : ℝ) ^ Fintype.card ι ≤ 6 * (6 : ℝ) ^ Fintype.card ι)
    (E : Equiv.Perm (Fin (k * 4 * 3)) → Prop)
    (f : (Fin c → Fin (k * 3)) × (ι → Fin 4) → ι → Fin (k * 4 * 3))
    (hE : ∀ π, E π → ∃ p, f p = fun i ↦ π (a i)) :
    prob E ≤ 6 / (k : ℝ) ^ 6 := by
  classical
  let G : Finset (ι → Fin (k * 4 * 3)) := Finset.univ.image f
  have hprob : prob E ≤ (#G : ℝ) * ((k * 4 * 3 - Fintype.card ι)! : ℝ) / ((k * 4 * 3)! : ℝ) := by
    rw [prob_def, Fintype.card_perm, Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : Finset.univ.filter E ⊆ G.biUnion fun b ↦
        Finset.univ.filter fun π : Equiv.Perm (Fin (k * 4 * 3)) ↦ ∀ i : ι, π (a i) = b i := by
      intro π hπ
      obtain ⟨p, hp⟩ := hE π (Finset.mem_filter.mp hπ).2
      exact Finset.mem_biUnion.mpr ⟨fun i ↦ π (a i),
        Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ π, fun _ ↦ rfl⟩⟩
    have hfib : ∀ b : ι → Fin (k * 4 * 3),
        #(Finset.univ.filter fun π : Equiv.Perm (Fin (k * 4 * 3)) ↦ ∀ i : ι, π (a i) = b i) ≤
          (k * 4 * 3 - Fintype.card ι)! := fun b ↦ by
      by_cases hb : Injective b
      · exact (card_perm_restrict_eq ha hb).le
      · have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin (k * 4 * 3)) ↦
            ∀ i : ι, π (a i) = b i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun π _ hEq ↦ hb <| by
            rw [show b = π ∘ a from funext fun i ↦ (hEq i).symm]; exact π.injective.comp ha
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
      (Finset.sum_le_sum fun b _ ↦ hfib b).trans (by simp)
  have hG_r : (#G : ℝ) ≤ (3 * (k : ℝ)) ^ c * (4 : ℝ) ^ Fintype.card ι := by
    have hr : (#G : ℝ) ≤ ((k * 3 : ℕ) : ℝ) ^ c * (4 : ℝ) ^ Fintype.card ι := by
      exact_mod_cast (Finset.card_image_le.trans (by simp) :
        #G ≤ (k * 3) ^ c * 4 ^ Fintype.card ι)
    rwa [show ((k * 3 : ℕ) : ℝ) = 3 * (k : ℝ) by push_cast; ring] at hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < ((k * 4 * 3)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden : ((k * 4 * 3 - Fintype.card ι)! : ℝ) * (6 * (k : ℝ)) ^ Fintype.card ι ≤
      ((k * 4 * 3)! : ℝ) := by
    have h1 := sub_mul_pow_le_factorial (N := k * 4 * 3) (d := Fintype.card ι) (by omega)
    have h2 : (6 * k) ^ Fintype.card ι ≤ (k * 4 * 3 - Fintype.card ι) ^ Fintype.card ι :=
      Nat.pow_le_pow_left (by omega) _
    exact_mod_cast (Nat.mul_le_mul_left _ h2).trans h1
  have hG_k : (#G : ℝ) * (k : ℝ) ^ 6 ≤ 6 * (6 * (k : ℝ)) ^ Fintype.card ι := by
    calc (#G : ℝ) * (k : ℝ) ^ 6
        ≤ ((3 * (k : ℝ)) ^ c * (4 : ℝ) ^ Fintype.card ι) * (k : ℝ) ^ 6 := by gcongr
      _ = ((3 : ℝ) ^ c * (4 : ℝ) ^ Fintype.card ι) * ((k : ℝ) ^ c * (k : ℝ) ^ 6) := by
            rw [mul_pow]; ring
      _ = ((3 : ℝ) ^ c * (4 : ℝ) ^ Fintype.card ι) * (k : ℝ) ^ Fintype.card ι := by
            rw [← pow_add, hpow]
      _ ≤ (6 * (6 : ℝ) ^ Fintype.card ι) * (k : ℝ) ^ Fintype.card ι := by gcongr
      _ = 6 * (6 * (k : ℝ)) ^ Fintype.card ι := by rw [mul_pow]; ring
  refine hprob.trans ?_
  rw [div_le_div_iff₀ hfact_pos (pow_pos hk_pos 6)]
  calc (#G : ℝ) * ((k * 4 * 3 - Fintype.card ι)! : ℝ) * (k : ℝ) ^ 6
      = ((k * 4 * 3 - Fintype.card ι)! : ℝ) * ((#G : ℝ) * (k : ℝ) ^ 6) := by ring
    _ ≤ ((k * 4 * 3 - Fintype.card ι)! : ℝ) * (6 * (6 * (k : ℝ)) ^ Fintype.card ι) := by gcongr
    _ = 6 * (((k * 4 * 3 - Fintype.card ι)! : ℝ) * (6 * (k : ℝ)) ^ Fintype.card ι) := by ring
    _ ≤ 6 * ((k * 4 * 3)! : ℝ) := by gcongr

private def badPairEvent {n m : ℕ} (h : n * 3 = m * 4) (p : Fin n × Fin n)
    (π : Equiv.Perm (Fin (n * 3))) : Prop :=
  ∀ j : Fin 3, checkOf h π p.2 j = checkOf h π p.1 j

private def vertSockets {n t : ℕ} (vs : Fin t → Fin n) : Fin t × Fin 3 → Fin (n * 3) :=
  fun p ↦ leftSocketEquiv n 3 (vs p.1, p.2)

private lemma vertSockets_injective {n t : ℕ} {vs : Fin t → Fin n} (hvs : Injective vs) :
    Injective (vertSockets vs) := fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦ by
  have h := Prod.mk.inj ((leftSocketEquiv n 3).injective hEq)
  exact Prod.ext (hvs h.1) h.2

private def blockTarget {k : ℕ} (h : k * 4 * 3 = k * 3 * 4) (t : Fin 3 → Fin k) :
    Fin 2 × Fin 3 → Fin (k * 4 * 3) :=
  fun (b, j) ↦
    rightSocketEquiv h
      (⟨(t j).1 + j.1 * k, by have := (t j).2; have := j.2; nlinarith⟩, ⟨b.1, by omega⟩)

private lemma prob_badPairEvent_ge {k : ℕ} (hk : 2 ≤ k) (h : k * 4 * 3 = k * 3 * 4)
    {p : Fin (k * 4) × Fin (k * 4)} (hne : p.1 ≠ p.2) :
    1 / (2985984 * (k : ℝ) ^ 3) ≤ prob (badPairEvent h p) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < ((k * 4 * 3)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let vs : Fin 2 → Fin (k * 4) := ![p.1, p.2]
  have hvs : Injective vs := fun a b hEq ↦ by fin_cases a <;> fin_cases b <;> simp_all [vs]
  have htarget_inj : ∀ t : Fin 3 → Fin k, Injective (blockTarget h t) :=
    fun t ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ hEq ↦ by
      have h' := Prod.mk.inj ((rightSocketEquiv h).injective hEq)
      have h1 := congrArg Fin.val h'.1; have h2 := congrArg Fin.val h'.2
      dsimp only at h1 h2; have := (t j₁).2; have := (t j₂).2
      have hj : j₁.1 = j₂.1 := by
        rcases lt_trichotomy j₁.1 j₂.1 with _ | hEq' | _ <;> [nlinarith; exact hEq'; nlinarith]
      exact Prod.ext (Fin.ext h2) (Fin.ext hj)
  have hmap_inj : Injective (blockTarget h) := fun t₁ t₂ hEq ↦ funext fun j ↦ by
    have h1 := congrArg (fun x : Fin (k * 3) × Fin 4 ↦ x.1.1)
      ((rightSocketEquiv h).injective (congrFun hEq (0, j)))
    dsimp only at h1; exact Fin.ext (by omega)
  let U : Finset (Fin 3 → Fin k) := Finset.univ
  let fiber : (Fin 3 → Fin k) → Finset (Equiv.Perm (Fin (k * 4 * 3))) := fun t ↦
    Finset.univ.filter fun π ↦ ∀ q : Fin 2 × Fin 3, π (vertSockets vs q) = blockTarget h t q
  have hsub : U.biUnion fiber ⊆ Finset.univ.filter (badPairEvent h p) := by
    intro π hπ
    obtain ⟨t, _, hπt⟩ := Finset.mem_biUnion.mp hπ
    have hEq := (Finset.mem_filter.mp hπt).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    rw [checkOf_def, checkOf_def]
    have h0 : π (leftSocketEquiv (k * 4) 3 (p.1, j)) = blockTarget h t (0, j) := hEq (0, j)
    have h1 : π (leftSocketEquiv (k * 4) 3 (p.2, j)) = blockTarget h t (1, j) := hEq (1, j)
    rw [h0, h1, blockTarget, blockTarget, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hdisj : (U : Set _).PairwiseDisjoint fiber := fun t₁ _ t₂ _ hne' ↦
    Finset.disjoint_left.mpr fun π h₁ h₂ ↦ hne' <| hmap_inj <| funext fun q ↦
      ((Finset.mem_filter.mp h₁).2 q).symm.trans ((Finset.mem_filter.mp h₂).2 q)
  have hcard : k ^ 3 * (k * 4 * 3 - 6)! ≤ #(Finset.univ.filter (badPairEvent h p)) := by
    calc k ^ 3 * (k * 4 * 3 - 6)!
        = ∑ _t ∈ U, (k * 4 * 3 - 6)! := by simp [U]
      _ = ∑ t ∈ U, #(fiber t) := Finset.sum_congr rfl fun t _ ↦ by
            have h6 : Fintype.card (Fin 2 × Fin 3) = 6 := by decide
            rw [← h6, ← card_perm_restrict_eq (vertSockets_injective hvs) (htarget_inj t)]
      _ = #(U.biUnion fiber) := (Finset.card_biUnion hdisj).symm
      _ ≤ #(Finset.univ.filter (badPairEvent h p)) := Finset.card_le_card hsub
  have hcard_r : (k : ℝ) ^ 3 * ((k * 4 * 3 - 6)! : ℝ) ≤
      (#(Finset.univ.filter (badPairEvent h p)) : ℝ) := by exact_mod_cast hcard
  have hfact_le : ((k * 4 * 3)! : ℝ) ≤ ((k * 4 * 3 - 6)! : ℝ) * (12 * (k : ℝ)) ^ 6 := by
    have h1 : ((k * 4 * 3)! : ℝ) ≤ ((k * 4 * 3 - 6)! : ℝ) * ((k * 4 * 3 : ℕ) : ℝ) ^ 6 := by
      exact_mod_cast factorial_le_sub_mul_pow (N := k * 4 * 3) (d := 6) (by omega)
    rwa [show ((k * 4 * 3 : ℕ) : ℝ) = 12 * (k : ℝ) by push_cast; ring] at h1
  rw [prob_def, Fintype.card_perm, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) hfact_pos, one_mul]
  have h12 : (12 * (k : ℝ)) ^ 6 = (k : ℝ) ^ 3 * (2985984 * (k : ℝ) ^ 3) := by ring
  calc ((k * 4 * 3)! : ℝ)
      ≤ ((k * 4 * 3 - 6)! : ℝ) * (12 * (k : ℝ)) ^ 6 := hfact_le
    _ = ((k : ℝ) ^ 3 * ((k * 4 * 3 - 6)! : ℝ)) * (2985984 * (k : ℝ) ^ 3) := by rw [h12]; ring
    _ ≤ (#(Finset.univ.filter (badPairEvent h p)) : ℝ) * (2985984 * (k : ℝ) ^ 3) := by gcongr

private lemma prob_inter_badPairEvent_le {k : ℕ} (hk : 2 ≤ k) (h : k * 4 * 3 = k * 3 * 4)
    {p q : Fin (k * 4) × Fin (k * 4)} (hp : p.1 < p.2) (hq : q.1 < q.2) (hpq : p ≠ q) :
    prob (fun π ↦ badPairEvent h p π ∧ badPairEvent h q π) ≤ 6 / (k : ℝ) ^ 6 := by
  by_cases hdisj : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  · let vs : Fin 4 → Fin (k * 4) := ![p.1, p.2, q.1, q.2]
    have hvs : Injective vs := fun a b hEq ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [vs, hp.ne, hp.ne.symm, hq.ne, hq.ne.symm]
    refine prob_image_le_six_div (c := 6) hk (vertSockets_injective hvs) (by decide) (by decide)
      (by norm_num [Fintype.card_prod]) _
      (fun cs r ↦ rightSocketEquiv h
        (cs.1 ⟨if r.1.1 < 2 then r.2.1 else r.2.1 + 3, by split_ifs <;> omega⟩, cs.2 r)) ?_
    rintro π ⟨hpπ, hqπ⟩
    let c : Fin 6 → Fin (k * 3) := fun b ↦
      if hb : b.1 < 3 then checkOf h π p.1 ⟨b.1, hb⟩ else checkOf h π q.1 ⟨b.1 - 3, by omega⟩
    let s : Fin 4 × Fin 3 → Fin 4 := fun r ↦ ((rightSocketEquiv h).symm (π (vertSockets vs r))).2
    refine ⟨(c, s), funext fun ⟨a, j⟩ ↦ ?_⟩
    apply (rightSocketEquiv h).symm.injective
    rw [Equiv.symm_apply_apply]
    refine Prod.ext ?_ rfl
    change c ⟨if a.1 < 2 then j.1 else j.1 + 3, _⟩ = checkOf h π (vs a) j
    fin_cases a
    · simp [c, vs, j.2]
    · simp only [c, vs, show (1 : ℕ) < 2 by decide, ↓reduceIte, j.2, ↓reduceDIte]
      exact (hpπ j).symm
    · simp [c, vs, show ¬ j.1 + 3 < 3 by omega]
    · simp only [c, vs, show ¬ (3 : ℕ) < 2 by decide, ↓reduceIte, show ¬ j.1 + 3 < 3 by omega,
        ↓reduceDIte, Nat.add_sub_cancel]
      exact (hqπ j).symm
  · have htri : ∃ u v w : Fin (k * 4), u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ∀ π, (badPairEvent h p π ∧ badPairEvent h q π) →
          (∀ j : Fin 3, checkOf h π v j = checkOf h π u j) ∧
          (∀ j : Fin 3, checkOf h π w j = checkOf h π u j) := by
      by_cases h11 : p.1 = q.1
      · exact ⟨p.1, p.2, q.2, hp.ne, (h11 ▸ hq).ne, fun h22 ↦ hpq (Prod.ext h11 h22),
          fun π ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).trans (by rw [← h11])⟩⟩
      · by_cases h12 : p.1 = q.2
        · exact ⟨q.1, q.2, p.2, hq.ne, (lt_trans hq (h12 ▸ hp)).ne, (h12 ▸ hp).ne,
            fun π ⟨h1, h2⟩ ↦ ⟨h2, fun j ↦ (h1 j).trans (h12 ▸ h2 j)⟩⟩
        · by_cases h21 : p.2 = q.1
          · exact ⟨p.1, p.2, q.2, hp.ne, (lt_trans hp (h21 ▸ hq)).ne, (h21 ▸ hq).ne,
              fun π ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).trans (h21 ▸ h1 j)⟩⟩
          · have h22 : p.2 = q.2 := by tauto
            exact ⟨p.1, p.2, q.1, hp.ne, h11, (h22 ▸ hq).ne.symm,
              fun π ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).symm.trans (h22 ▸ h1 j)⟩⟩
    obtain ⟨u, v, w, huv, huw, hvw, himp⟩ := htri
    let vs : Fin 3 → Fin (k * 4) := ![u, v, w]
    have hvs : Injective vs := fun a b hEq ↦ by fin_cases a <;> fin_cases b <;> simp_all [vs]
    refine prob_image_le_six_div (c := 3) hk (vertSockets_injective hvs) (by decide) (by decide)
      (by norm_num [Fintype.card_prod]) _ (fun cs r ↦ rightSocketEquiv h (cs.1 r.2, cs.2 r)) ?_
    intro π hπ
    obtain ⟨hvu, hwu⟩ := himp π hπ
    refine ⟨(fun j ↦ checkOf h π u j,
      fun r ↦ ((rightSocketEquiv h).symm (π (vertSockets vs r))).2), funext fun ⟨a, j⟩ ↦ ?_⟩
    apply (rightSocketEquiv h).symm.injective
    rw [Equiv.symm_apply_apply]
    refine Prod.ext ?_ rfl
    change checkOf h π u j = checkOf h π (vs a) j
    fin_cases a <;> [rfl; exact (hvu j).symm; exact (hwu j).symm]

private lemma prob_not_uniqueNeighborExpander_three_four_ge {k : ℕ} (hk : 3200000000 ≤ k)
    (h : k * 4 * 3 = k * 3 * 4) {δ : ℝ} (hδ : 2 ≤ δ * ((k * 4 : ℕ) : ℝ)) :
    1 / (2000000 * (k : ℝ)) ≤
      prob (fun π : Equiv.Perm (Fin (k * 4 * 3)) ↦
        ¬ IsUniqueNeighborExpander h π δ ((1 / 4 : ℝ) * (3 : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : Finset (Fin (k * 4) × Fin (k * 4)) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hP_ge : 4 * (k : ℝ) ^ 2 ≤ (#P : ℝ) := by
    let f : Fin (2 * k) × Fin (2 * k) → Fin (k * 4) × Fin (k * 4) :=
      fun ⟨a, b⟩ ↦ (⟨a.1, by omega⟩, ⟨b.1 + 2 * k, by omega⟩)
    have hf_inj : Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq ↦ by
      simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hEq
      exact Prod.ext (Fin.ext hEq.1) (Fin.ext (Nat.add_right_cancel hEq.2))
    have hsub : (Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).image f ⊆ P := by
      intro p hp; obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.1 < b.1 + 2 * k; omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hcard
    exact_mod_cast (by nlinarith : 4 * k ^ 2 ≤ #P)
  have hP_le : (#P : ℝ) ≤ 16 * (k : ℝ) ^ 2 := by
    have hnat : #P ≤ (k * 4) * (k * 4) := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_filter_le
        (Finset.univ : Finset (Fin (k * 4) × Fin (k * 4))) _
    exact_mod_cast hnat.trans_eq (by ring)
  have himp : prob (fun π ↦ ∃ p ∈ P, badPairEvent h p π) ≤
      prob (fun π : Equiv.Perm (Fin (k * 4 * 3)) ↦
        ¬ IsUniqueNeighborExpander h π δ ((1 / 4 : ℝ) * (3 : ℝ))) := by
    refine prob_mono fun π ⟨p, hpP, hbad⟩ hun ↦ ?_
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2
    let S : Finset (Fin (k * 4)) := {p.1, p.2}
    have hScard : #S = 2 := Finset.card_pair hp_lt.ne
    have hbd := ((isUniqueNeighborExpander_iff h π δ ((1 / 4 : ℝ) * 3)).mp hun).2.2 S
      (by rw [hScard]; simpa using hδ)
    have hempty : uniqueNeighborChecks h π S = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
        have h1 := (mem_uniqueNeighborChecks_iff h π S c).mp hc
        rw [Finset.sum_pair hp_lt.ne] at h1
        have hmult : edgeMultiplicity h π c p.2 = edgeMultiplicity h π c p.1 := by
          rw [edgeMultiplicity_def, edgeMultiplicity_def]; congr 1; ext j; simp [hbad j]
        omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, hScard] at hbd; norm_num at hbd
  have hbonf := prob_bonferroni P (badPairEvent h)
  have hsum1_ge : 1 / (1000000 * (k : ℝ)) ≤ ∑ p ∈ P, prob (badPairEvent h p) := by
    calc 1 / (1000000 * (k : ℝ))
        ≤ 4 * (k : ℝ) ^ 2 * (1 / (2985984 * (k : ℝ) ^ 3)) := by
            rw [show 4 * (k : ℝ) ^ 2 * (1 / (2985984 * (k : ℝ) ^ 3)) = 1 / (746496 * (k : ℝ)) by
              field_simp [hk_pos.ne']; ring, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
      _ ≤ (#P : ℝ) * (1 / (2985984 * (k : ℝ) ^ 3)) := by gcongr
      _ = ∑ _p ∈ P, (1 / (2985984 * (k : ℝ) ^ 3)) := by simp
      _ ≤ ∑ p ∈ P, prob (badPairEvent h p) := Finset.sum_le_sum fun p hpP ↦
            prob_badPairEvent_ge (by omega) h (Finset.mem_filter.mp hpP).2.ne
  have hsum2_le : ∑ p ∈ P, ∑ q ∈ P.erase p,
        prob (fun π ↦ badPairEvent h p π ∧ badPairEvent h q π) ≤ 1536 / (k : ℝ) ^ 2 := by
    calc ∑ p ∈ P, ∑ q ∈ P.erase p, prob (fun π ↦ badPairEvent h p π ∧ badPairEvent h q π)
        ≤ ∑ p ∈ P, ∑ _q ∈ P.erase p, (6 / (k : ℝ) ^ 6) :=
            Finset.sum_le_sum fun p hpP ↦ Finset.sum_le_sum fun q hqP ↦
              prob_inter_badPairEvent_le (by omega) h (Finset.mem_filter.mp hpP).2
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqP)).2
                (Finset.mem_erase.mp hqP).1.symm
      _ ≤ ∑ _p ∈ P, (#P : ℝ) * (6 / (k : ℝ) ^ 6) :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact Finset.erase_subset p P
      _ = (#P : ℝ) ^ 2 * (6 / (k : ℝ) ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (16 * (k : ℝ) ^ 2) ^ 2 * (6 / (k : ℝ) ^ 6) := by gcongr
      _ = 1536 / (k : ℝ) ^ 2 := by field_simp [hk_pos.ne']; ring
  have hk_big : (3200000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgap : 1536 / (k : ℝ) ^ 2 ≤ 1 / (2000000 * (k : ℝ)) := by
    rw [div_le_div_iff₀ (pow_pos hk_pos 2) (by positivity)]; nlinarith
  have hdiff : 1 / (2000000 * (k : ℝ)) = 1 / (1000000 * (k : ℝ)) - 1 / (2000000 * (k : ℝ)) := by
    field_simp [hk_pos.ne']; ring
  linarith

/-- **Compiling Counterexample for the Failure-Probability Exponent Discrepancy**:
at `(ℓ, r) = (3, 4)` and `η = 1 / 4` (which satisfies `0 < η < 1 - 2 / 3`), the printed bound
`O(n ^ (-(1 - η) * ℓ + 1)) = O(n ^ (-5 / 4))` fails for every `δ > 0` and every constant `C`,
because two-vertex check collisions force failure probability `Ω(1 / n)`. -/
theorem errata_gallagerexp_exponent_false :
    ∀ δ : ℝ, 0 < δ → ∀ C : ℝ,
      ∃ k : ℕ, 1 ≤ k ∧
        C * ((k * (4 / Nat.gcd 3 4) : ℕ) : ℝ) ^ (-(1 - (1 / 4 : ℝ)) * (3 : ℝ) + 1) <
          prob (fun π : Equiv.Perm (Fin (k * (4 / Nat.gcd 3 4) * 3)) ↦
            ¬ IsUniqueNeighborExpander (scaledBalance 3 4 k) π δ ((1 / 4 : ℝ) * (3 : ℝ))) := by
  intro δ hδ C
  let M : ℝ := max (500000 * C) 0 + 1
  have hM_pos : 0 < M := by positivity
  let k : ℕ := max 3200000000 (max (⌈1 / (2 * δ)⌉₊) (⌈M ^ 4 / 4⌉₊))
  have hk1 : 3200000000 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_le : 2 ≤ δ * ((k * 4 : ℕ) : ℝ) := by
    have hkδ : 1 / (2 * δ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * δ)).mp hkδ
    push_cast; linarith
  have hM_le : M ^ 4 ≤ 4 * (k : ℝ) := by
    have hkM : M ^ 4 / 4 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
    linarith
  have hlb := prob_not_uniqueNeighborExpander_three_four_ge hk1 (scaledBalance 3 4 k) hδ_le
  refine ⟨k, by omega, lt_of_lt_of_le ?_ hlb⟩
  have hn_eq : ((k * (4 / Nat.gcd 3 4) : ℕ) : ℝ) = 4 * (k : ℝ) := by
    rw [show 4 / Nat.gcd 3 4 = 4 by decide]; push_cast; ring
  rw [hn_eq, show -(1 - (1 / 4 : ℝ)) * (3 : ℝ) + 1 = -(5 / 4 : ℝ) by norm_num]
  have h4k_pos : 0 < 4 * (k : ℝ) := by positivity
  by_cases hC : C ≤ 0
  · have hneg := mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg h4k_pos.le (-(5 / 4 : ℝ)))
    linarith [show (0 : ℝ) < 1 / (2000000 * (k : ℝ)) by positivity]
  · push Not at hC
    have hroot : M ≤ (4 * (k : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg hM_pos.le 4) hM_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast M 4, ← Real.rpow_mul hM_pos.le] at h1; norm_num at h1; exact h1
    have h500C : 500000 * C < (4 * (k : ℝ)) ^ (1 / 4 : ℝ) :=
      lt_of_lt_of_le (by simp only [M]; linarith [le_max_left (500000 * C) 0]) hroot
    have hrpow_split : (4 * (k : ℝ)) ^ (-(5 / 4 : ℝ)) =
        ((4 * (k : ℝ)) * (4 * (k : ℝ)) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.rpow_neg h4k_pos.le, show (5 / 4 : ℝ) = 1 + (1 / 4 : ℝ) by norm_num,
        Real.rpow_add h4k_pos, Real.rpow_one]
    rw [hrpow_split, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end GallagerExpansion

end Papers.arxiv_2507_13342
