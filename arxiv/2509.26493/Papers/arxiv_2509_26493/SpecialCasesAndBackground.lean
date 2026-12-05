module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaël Dillies, Matthew Johnson, Aleksandra
   Kowalska, "A Generalisation of Sperner's Theorem Using Weighted Chains", arXiv:2509.26493,
   https://arxiv.org/abs/2509.26493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ModularBinomialSum
public import PaperLib.Order.Chain.BoundedSymmetricChain
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2509_26493.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Special Cases, Katona's Bounded-Length Chains, and Modular Binomial Layer Comparison

This module formalizes the boundary and special-regime results, background extremal theorems in
the $\ell_1$ metric, and the modular binomial sum comparison lemma from `arXiv:2509.26493` under
standard Lean axioms:

1. **General modular sum layers and the $k = 0$ and $k = n$ boundaries**: validity of
   `modSumLayer d n (d * k + 1) r` for all `d, n, k, r`, complete characterization of the
   $k = 0$ boundary (`optimalTernarySet n 0 = Finset.univ`), and equivalence between
   `k = n` bounded-width antichains and classical Sperner antichains.
2. **The $k = 1$ regime and non-uniqueness**: sharp upper bound `#A ≤ (d + 1) ^ (n - 1)`,
   exact attainment by every residue class modulo `d + 1`, and non-uniqueness of extremal
   sets in $\{0, 1, 2\}^n$ at `k = 1` for `1 ≤ n`.
3. **The $n / 2 \le k \le n$ regime via products of symmetric chain decompositions**:
   splitting general cuboids into $X \times Y$ (`Fin (n / 2)` and `Fin (n - n / 2)`),
   proving `#(A ∩ (C ×ˢ D)) ≤ min #C #D` and `#(B ∩ (C ×ˢ D)) = min #C #D` for symmetric
   chains `C ∈ 𝒞, D ∈ 𝒟`, and summing over `𝒞 ×ˢ 𝒟` to establish optimality of the middle
   rank layer.
4. **Katona's theorem, Katona's bounded-length chain lemma, and the $\ell_1$-difference
   problem**: equivalence of the Hamming-width and $\ell_1$-difference conditions at `d = 1`,
   Katona's subset-difference bound and attainment on `Finset (Fin n)`, ordered unit-step
   tuple chain decompositions of cuboids (`IsCuboidUnitStepChain`) with parity counterexample
   on `{0, 1}^1`, and exact solution of the $\ell_1$-difference cuboid problem as the maximum
   modular rank-layer size with counterexample to middle-residue optimality at `d = 5`.
5. **Modular binomial sum comparison**: strict midpoint-distance ordering of
   `Nat.modChooseSum (k + 1) n m` for `2 ≤ k`, characterization of optimal middle residues,
   and counterexample showing modulus `k` (rather than `k + 1`) fails in the index set.

## Main declarations

- `Papers.arxiv_2509_26493.isBoundedWidthAntichain_iff_isCuboidBoundedWidthAntichain`,
  `Papers.arxiv_2509_26493.modSumLayer_eq_modRankLayer`,
  `Papers.arxiv_2509_26493.cubeLayer_eq_rankLayer`,
  `Papers.arxiv_2509_26493.coordSum_sub_le_mul_strictDiffCount`,
  `Papers.arxiv_2509_26493.isBoundedWidthAntichain_modSumLayer`,
  `Papers.arxiv_2509_26493.optimalTernarySet_isBoundedWidthAntichain`.
- `Papers.arxiv_2509_26493.isBoundedWidthAntichain_zero`,
  `Papers.arxiv_2509_26493.modSumLayer_one`,
  `Papers.arxiv_2509_26493.optimalTernarySet_zero`,
  `Papers.arxiv_2509_26493.card_le_optimalTernarySet_zero`,
  `Papers.arxiv_2509_26493.eq_optimalTernarySet_zero_iff`,
  `Papers.arxiv_2509_26493.isCuboidBoundedWidthAntichain_card_iff_isAntichain`,
  `Papers.arxiv_2509_26493.isBoundedWidthAntichain_self_iff_isAntichain`.
- `Papers.arxiv_2509_26493.card_le_of_isBoundedWidthAntichain_one`,
  `Papers.arxiv_2509_26493.card_modSumLayer_one`,
  `Papers.arxiv_2509_26493.modSumLayer_ternary_one_ne_optimalTernarySet`,
  `Papers.arxiv_2509_26493.counterexample_main_theorem_unique_k_eq_one`.
- `Papers.arxiv_2509_26493.card_inter_product_le_min_of_isChain`,
  `Papers.arxiv_2509_26493.card_middleRank_inter_symmChain_prod_eq_min`,
  `Papers.arxiv_2509_26493.symmChainDecomp_prod_card_eq_and_le`,
  `Papers.arxiv_2509_26493.isCuboidBoundedWidthAntichain_rankLayer`,
  `Papers.arxiv_2509_26493.card_le_middle_rankLayer_of_isCuboidBoundedWidthAntichain`,
  `Papers.arxiv_2509_26493.isBoundedWidthAntichain_cubeLayer`,
  `Papers.arxiv_2509_26493.card_le_middle_cubeLayer_of_two_mul_ge`.
- `Papers.arxiv_2509_26493.isCuboidBoundedL1Antichain_iff_le_sub_chainProdRank`,
  `Papers.arxiv_2509_26493.isCuboidBoundedL1Antichain_iff_isBoundedWidthAntichain_bool`,
  `Papers.arxiv_2509_26493.katona_theorem_card_le`,
  `Papers.arxiv_2509_26493.katona_theorem_modRankLayer`,
  `Papers.arxiv_2509_26493.katona_theorem`,
  `Papers.arxiv_2509_26493.IsCuboidUnitStepChain`,
  `Papers.arxiv_2509_26493.katona_lemma`,
  `Papers.arxiv_2509_26493.counterexample_katona_lemma_even_sum`,
  `Papers.arxiv_2509_26493.isCuboidBoundedL1Antichain_modRankLayer`,
  `Papers.arxiv_2509_26493.exists_modRankLayer_optimal_cuboidBoundedL1Antichain`,
  `Papers.arxiv_2509_26493.card_le_sup_modRankLayer_of_isCuboidBoundedL1Antichain`,
  `Papers.arxiv_2509_26493.isCuboidBoundedL1Antichain_modSumLayer`,
  `Papers.arxiv_2509_26493.card_le_sup_modSumLayer_of_isCuboidBoundedL1Antichain`,
  `Papers.arxiv_2509_26493.counterexample_another_problem_middle_residue`.
- `Papers.arxiv_2509_26493.layers_modulo_largest`,
  `Papers.arxiv_2509_26493.layers_modulo_largest_le_iff`,
  `Papers.arxiv_2509_26493.layers_modulo_largest_eq_iff`,
  `Papers.arxiv_2509_26493.layers_modulo_largest_eq_middle_iff`,
  `Papers.arxiv_2509_26493.counterexample_layers_modulo_mod_k`.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.26493`):

- Section 1, `\label{the_main_problem}` and lines 89–93 ($k = 1$ case and $k = 0$ boundary of
  `\label{the_main_theorem}`): `isBoundedWidthAntichain_modSumLayer`,
  `isBoundedWidthAntichain_zero`, `optimalTernarySet_zero`, `eq_optimalTernarySet_zero_iff`,
  `card_le_of_isBoundedWidthAntichain_one`, `card_modSumLayer_one`.
- Section 1, lines 95–106 ($n / 2 \le k \le n$ via $X \times Y$ symmetric chain products) and
  Section 2.1, line 133 ($k = n$ Sperner reduction):
  `isCuboidBoundedWidthAntichain_card_iff_isAntichain`,
  `card_inter_product_le_min_of_isChain`,
  `card_middleRank_inter_symmChain_prod_eq_min`,
  `symmChainDecomp_prod_card_eq_and_le`,
  `card_le_middle_rankLayer_of_isCuboidBoundedWidthAntichain`,
  `card_le_middle_cubeLayer_of_two_mul_ge`.
- Section 2.2, and `\label{katona_lemma}`
  (lines 141–174): `isCuboidBoundedL1Antichain_iff_isBoundedWidthAntichain_bool`,
  `katona_theorem`, `IsCuboidUnitStepChain`, `katona_lemma`,
  `exists_modRankLayer_optimal_cuboidBoundedL1Antichain`,
  `card_le_sup_modRankLayer_of_isCuboidBoundedL1Antichain`.
- Appendix A, `\label{layers_modulo_largest}` (lines 987–1011): `layers_modulo_largest`,
  `layers_modulo_largest_le_iff`, `layers_modulo_largest_eq_iff`,
  `layers_modulo_largest_eq_middle_iff`.

## Formalization notes

See `Papers/arxiv_2509_26493/README.md` (`## Formalization Notes`) for documented statement
discrepancies formalized with counterexamples here:
- Non-uniqueness in `\label{the_main_theorem}` at $k = 1$:
  `modSumLayer_ternary_one_ne_optimalTernarySet` and
  `counterexample_main_theorem_unique_k_eq_one`.
- Odd first-plus-last coordinate sum in `\label{katona_lemma}` (where writing $2m$ for integer
  $m$ fails on $\{0, 1\}^1$ at $l = 3$): `counterexample_katona_lemma_even_sum`.
- Non-optimality of the middle residue $\lfloor d n / 2 \rfloor \bmod (k + 1)$ for general
  $d \ge 2$ in `\label{another_problem}` (witnessed at $d = 5, n = 1, k = 3$):
  `counterexample_another_problem_middle_residue`.
- Modulus $k + 1$ (rather than $k$) in the index set $L(n, m)$ of
  `\label{layers_modulo_largest}` (witnessed at $k = 2, n = 3, m = 1, m' = 3$):
  `counterexample_layers_modulo_mod_k`.
-/

public section

namespace Papers.arxiv_2509_26493

open scoped Finset

/-! ### Modular sum layers and the $k = 0$ and $k = n$ boundaries -/

/-- `IsBoundedWidthAntichain` on $\{0, \dots, d\}^n$ is equivalent to
`IsCuboidBoundedWidthAntichain` for the constant side-length profile `fun _ ↦ d`. -/
theorem isBoundedWidthAntichain_iff_isCuboidBoundedWidthAntichain {d n k : ℕ}
    {A : Finset (Fin n → Fin (d + 1))} :
    IsBoundedWidthAntichain d n k A ↔
      IsCuboidBoundedWidthAntichain (fun _ : Fin n ↦ d) k A := by
  simp only [isBoundedWidthAntichain_iff, isCuboidBoundedWidthAntichain_iff,
    strictDiffCount_apply]

/-- `modSumLayer` on $\{0, \dots, d\}^n$ coincides with `Order.modRankLayer` for
`Order.chainProdRank (fun _ ↦ d)`. -/
theorem modSumLayer_eq_modRankLayer (d n q r : ℕ) :
    modSumLayer d n q r =
      Order.modRankLayer (Order.chainProdRank (fun _ : Fin n ↦ d)) q r := by
  ext x
  simp only [mem_modSumLayer, Order.mem_modRankLayer_iff, coordSum_eq_chainProdRank]

/-- `cubeLayer` on $\{0, \dots, d\}^n$ coincides with `Order.rankLayer` for
`Order.chainProdRank (fun _ ↦ d)`. -/
theorem cubeLayer_eq_rankLayer (d n m : ℕ) :
    cubeLayer d n m =
      Order.rankLayer (Order.chainProdRank (fun _ : Fin n ↦ d)) m := by
  ext x
  simp only [mem_cubeLayer, Order.mem_rankLayer_iff, coordSum_eq_chainProdRank]

/-- For coordinatewise comparable points $x \le y$ in $\{0, \dots, d\}^n$, the coordinate-sum
difference $|y| - |x|$ is at most $d$ times the number of strictly increasing coordinates. -/
theorem coordSum_sub_le_mul_strictDiffCount {d n : ℕ} {x y : Fin n → Fin (d + 1)}
    (hxy : x ≤ y) : coordSum y - coordSum x ≤ d * strictDiffCount x y := by
  have hsum_add : coordSum x + ∑ i : Fin n, ((y i).val - (x i).val) = coordSum y := by
    rw [coordSum_apply, coordSum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by have := Fin.val_le_of_le (hxy i); omega
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (y i).val - (x i).val ≤ if i ∈ strictDiffCoords x y then d else 0 := by
    intro i _
    by_cases hlt : i ∈ strictDiffCoords x y
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
      have := (y i).isLt; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
      rw [mem_strictDiffCoords] at hlt
      have hle := Fin.val_le_of_le (hxy i)
      have hge : (y i).val ≤ (x i).val := not_lt.mp fun h ↦ hlt (Fin.lt_def.mpr h)
      omega
  have hsum_le : ∑ i : Fin n, ((y i).val - (x i).val) ≤ d * strictDiffCount x y := by
    calc ∑ i : Fin n, ((y i).val - (x i).val)
        ≤ ∑ i : Fin n, if i ∈ strictDiffCoords x y then d else 0 :=
          Finset.sum_le_sum hterm
      _ = ∑ _i ∈ strictDiffCoords x y, d := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = d * strictDiffCount x y := by
          rw [Finset.sum_const, smul_eq_mul, strictDiffCoords_def, ← strictDiffCount_apply,
            Nat.mul_comm]
  omega

/-- Every modular coordinate-sum layer
$\{x \in \{0, \dots, d\}^n : |x| \equiv r \pmod{dk + 1}\}$ is a bounded-width antichain of
parameter $k$. -/
theorem isBoundedWidthAntichain_modSumLayer (d n k r : ℕ) :
    IsBoundedWidthAntichain d n k (modSumLayer d n (d * k + 1) r) := by
  rw [isBoundedWidthAntichain_iff]
  intro x hx y hy hne hxy
  rw [modSumLayer_eq_modRankLayer] at hx hy
  have hgap : d * k + 1 ≤
      Order.chainProdRank (fun _ : Fin n ↦ d) y -
        Order.chainProdRank (fun _ : Fin n ↦ d) x :=
    Order.le_sub_rank_of_mem_modRankLayer
      (fun _ _ h ↦ Order.chainProdRank_strictMono _ h) (d * k + 1) r hx hy hne hxy
  rw [← coordSum_eq_chainProdRank, ← coordSum_eq_chainProdRank] at hgap
  have hle := coordSum_sub_le_mul_strictDiffCount hxy
  by_contra hnot
  have hmul : d * strictDiffCount x y ≤ d * k := Nat.mul_le_mul_left d (not_lt.mp hnot)
  omega

/-- For all `n k : ℕ`, `optimalTernarySet n k` satisfies `IsBoundedWidthAntichain 2 n k` as an
instance of `isBoundedWidthAntichain_modSumLayer`. -/
theorem optimalTernarySet_isBoundedWidthAntichain (n k : ℕ) :
    IsBoundedWidthAntichain 2 n k (optimalTernarySet n k) := by
  rw [optimalTernarySet_def]
  exact isBoundedWidthAntichain_modSumLayer 2 n k n

/-- At $k = 0$, every subset $A \subseteq \{0, \dots, d\}^n$ is a bounded-width antichain of
parameter $0$, since any two distinct comparable points strictly differ on at least one
coordinate. -/
theorem isBoundedWidthAntichain_zero (d n : ℕ) (A : Finset (Fin n → Fin (d + 1))) :
    IsBoundedWidthAntichain d n 0 A := by
  rw [isBoundedWidthAntichain_iff]
  intro x _ y _ hne hxy
  have hex : ∃ i : Fin n, x i < y i := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ le_antisymm (hxy i) (hall i))
  obtain ⟨i, hi⟩ := hex
  rw [strictDiffCount_apply]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- At modulus $q = 1$, every modular coordinate-sum layer equals the full cube
`Finset.univ`. -/
@[simp]
theorem modSumLayer_one (d n r : ℕ) : modSumLayer d n 1 r = Finset.univ := by
  ext x; simp [Nat.mod_one]

/-- At $k = 0$, `optimalTernarySet n 0` is the entire ternary cube `Finset.univ`. -/
@[simp]
theorem optimalTernarySet_zero (n : ℕ) : optimalTernarySet n 0 = Finset.univ := by
  rw [optimalTernarySet_def]
  exact modSumLayer_one 2 n n

/-- At $k = 0$, every subset $A \subseteq \{0, 1, 2\}^n$ has cardinality at most
`#(optimalTernarySet n 0)`. -/
theorem card_le_optimalTernarySet_zero (n : ℕ) (A : Finset (Fin n → Fin 3)) :
    #A ≤ #(optimalTernarySet n 0) := by
  rw [optimalTernarySet_zero]
  exact Finset.card_le_univ A

/-- At $k = 0$, `optimalTernarySet n 0` is the unique subset of $\{0, 1, 2\}^n$ of maximum
cardinality. -/
theorem eq_optimalTernarySet_zero_iff (n : ℕ) (A : Finset (Fin n → Fin 3)) :
    #A = #(optimalTernarySet n 0) ↔ A = optimalTernarySet n 0 := by
  rw [optimalTernarySet_zero]
  exact ⟨fun h ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ A) h.ge,
    fun h ↦ congrArg Finset.card h⟩

/-- On a finite cuboid indexed by `ι`, the bounded-width antichain condition at parameter
`Fintype.card ι` is equivalent to being a classical `IsAntichain`. -/
theorem isCuboidBoundedWidthAntichain_card_iff_isAntichain {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (A : Finset ((i : ι) → Fin (d i + 1))) :
    IsCuboidBoundedWidthAntichain d (Fintype.card ι) A ↔
      IsAntichain (· ≤ ·) (A : Set ((i : ι) → Fin (d i + 1))) := by
  rw [isCuboidBoundedWidthAntichain_iff]
  refine ⟨fun hA x hx y hy hne hxy ↦ ?_, fun hA x hx y hy hne hxy ↦ (hA hx hy hne hxy).elim⟩
  have hgt := hA x hx y hy hne hxy
  have hle : #(Finset.univ.filter fun i : ι ↦ x i < y i) ≤ Fintype.card ι :=
    (Finset.card_le_univ _).trans_eq Finset.card_univ
  omega

/-- On $\{0, \dots, d\}^n$, `IsBoundedWidthAntichain d n n A` is equivalent to `A` being a
classical Sperner antichain under coordinatewise order. -/
theorem isBoundedWidthAntichain_self_iff_isAntichain (d n : ℕ)
    (A : Finset (Fin n → Fin (d + 1))) :
    IsBoundedWidthAntichain d n n A ↔ IsAntichain (· ≤ ·) (A : Set (Fin n → Fin (d + 1))) := by
  rw [isBoundedWidthAntichain_iff_isCuboidBoundedWidthAntichain]
  simpa only [Fintype.card_fin] using
    isCuboidBoundedWidthAntichain_card_iff_isAntichain (fun _ : Fin n ↦ d) A

/-! ### The $k = 1$ regime and non-uniqueness counterexample -/

private lemma le_and_strictDiffCount_le_one_of_init_eq {d m : ℕ}
    {x y : Fin (m + 1) → Fin (d + 1)} (hinit : Fin.init x = Fin.init y)
    (hlast : x (Fin.last m) ≤ y (Fin.last m)) :
    x ≤ y ∧ strictDiffCount x y ≤ 1 := by
  refine ⟨fun i ↦ Fin.lastCases hlast (fun j ↦ (congrFun hinit j).le) i, ?_⟩
  have hsub : strictDiffCoords x y ⊆ {Fin.last m} := by
    intro i
    refine Fin.lastCases (fun _ ↦ Finset.mem_singleton_self _) (fun j hj ↦ ?_) i
    rw [mem_strictDiffCoords] at hj
    have heq : x j.castSucc = y j.castSucc := congrFun hinit j
    exact absurd hj (heq ▸ lt_irrefl _)
  have hcnt : strictDiffCount x y = #(strictDiffCoords x y) := by
    rw [strictDiffCount_apply, strictDiffCoords_def]
  exact hcnt ▸ (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

/-- For `1 ≤ n` and any `d : ℕ`, every subset $A \subseteq \{0, \dots, d\}^n$ satisfying
`IsBoundedWidthAntichain d n 1 A` has cardinality at most $(d + 1)^{n - 1}$. -/
theorem card_le_of_isBoundedWidthAntichain_one {d n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → Fin (d + 1))} (hA : IsBoundedWidthAntichain d n 1 A) :
    #A ≤ (d + 1) ^ (n - 1) := by
  rcases n with _ | m
  · omega
  · rw [Nat.add_sub_cancel]
    have hinj : (A : Set (Fin (m + 1) → Fin (d + 1))).InjOn Fin.init := by
      intro x hx y hy hinit
      by_contra hne
      rcases le_total (x (Fin.last m)) (y (Fin.last m)) with hlast | hlast
      · obtain ⟨hxy, hcnt⟩ := le_and_strictDiffCount_le_one_of_init_eq hinit hlast
        have hgt := isBoundedWidthAntichain_iff.mp hA x hx y hy hne hxy
        omega
      · obtain ⟨hyx, hcnt⟩ := le_and_strictDiffCount_le_one_of_init_eq hinit.symm hlast
        have hgt := isBoundedWidthAntichain_iff.mp hA y hy x hx (Ne.symm hne) hyx
        omega
    calc #A = #(A.image Fin.init) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.univ : Finset (Fin m → Fin (d + 1))) := Finset.card_le_univ _
      _ = (d + 1) ^ m := by simp

/-- For `1 ≤ n` and any `d r : ℕ`, the modular coordinate-sum layer
`modSumLayer d n (d + 1) r` has exact cardinality $(d + 1)^{n - 1}$. -/
theorem card_modSumLayer_one {d n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    #(modSumLayer d n (d + 1) r) = (d + 1) ^ (n - 1) := by
  have hbw : IsBoundedWidthAntichain d n 1 (modSumLayer d n (d + 1) r) := by
    simpa only [Nat.mul_one] using isBoundedWidthAntichain_modSumLayer d n 1 r
  refine le_antisymm (card_le_of_isBoundedWidthAntichain_one hn hbw) ?_
  rcases n with _ | m
  · omega
  · rw [Nat.add_sub_cancel]
    let prefSum : (Fin m → Fin (d + 1)) → ℕ := fun p ↦ ∑ i : Fin m, (p i).val
    let lastCoord : (Fin m → Fin (d + 1)) → Fin (d + 1) := fun p ↦
      ⟨if prefSum p % (d + 1) ≤ r % (d + 1) then
          r % (d + 1) - prefSum p % (d + 1)
        else
          d + 1 + r % (d + 1) - prefSum p % (d + 1), by
        have hr := Nat.mod_lt r (by omega : 0 < d + 1)
        have hp := Nat.mod_lt (prefSum p) (by omega : 0 < d + 1)
        split_ifs <;> omega⟩
    let extEmb : (Fin m → Fin (d + 1)) ↪ (Fin (m + 1) → Fin (d + 1)) :=
      ⟨fun p ↦ Fin.snoc p (lastCoord p), fun p₁ p₂ h ↦ by
        simpa using congrArg Fin.init h⟩
    have hsub : (Finset.univ : Finset (Fin m → Fin (d + 1))).map extEmb ⊆
        modSumLayer d (m + 1) (d + 1) r := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hx
      rw [mem_modSumLayer]
      have hcs : coordSum (extEmb p) = prefSum p + (lastCoord p).val := by
        rw [coordSum_apply, Fin.sum_univ_castSucc]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ congrArg Fin.val
            (Fin.snoc_castSucc (α := fun _ ↦ Fin (d + 1)) (lastCoord p) p i))
          (congrArg Fin.val (Fin.snoc_last (α := fun _ ↦ Fin (d + 1)) (lastCoord p) p))
      rw [hcs]
      have hdiv := Nat.div_add_mod (prefSum p) (d + 1)
      have hr := Nat.mod_lt r (by omega : 0 < d + 1)
      have hp := Nat.mod_lt (prefSum p) (by omega : 0 < d + 1)
      by_cases hle : prefSum p % (d + 1) ≤ r % (d + 1)
      · have heq : prefSum p + (lastCoord p).val =
            (d + 1) * (prefSum p / (d + 1)) + r % (d + 1) := by
          dsimp only [lastCoord]; simp only [hle, ↓reduceIte]; omega
        rw [heq, Nat.mul_add_mod, Nat.mod_mod]
      · have heq : prefSum p + (lastCoord p).val =
            (d + 1) * (prefSum p / (d + 1) + 1) + r % (d + 1) := by
          dsimp only [lastCoord]; simp only [hle, ↓reduceIte]
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [heq, Nat.mul_add_mod, Nat.mod_mod]
    calc (d + 1) ^ m
        = #((Finset.univ : Finset (Fin m → Fin (d + 1))).map extEmb) := by simp
      _ ≤ #(modSumLayer d (m + 1) (d + 1) r) := Finset.card_le_card hsub

/-- For every `1 ≤ n` and every residue `r : Fin 3` with `r.val ≠ n % 3`,
`modSumLayer 2 n 3 r.val` is a valid bounded-width antichain at $k = 1$ of the maximum
possible cardinality $3^{n - 1} = |\mathrm{optimalTernarySet}(n, 1)|$, yet is distinct from
`optimalTernarySet n 1`. -/
theorem modSumLayer_ternary_one_ne_optimalTernarySet {n : ℕ} (hn : 1 ≤ n) (r : Fin 3)
    (hr : r.val ≠ n % 3) :
    IsBoundedWidthAntichain 2 n 1 (modSumLayer 2 n 3 r.val) ∧
      #(modSumLayer 2 n 3 r.val) = #(optimalTernarySet n 1) ∧
      #(modSumLayer 2 n 3 r.val) = 3 ^ (n - 1) ∧
      modSumLayer 2 n 3 r.val ≠ optimalTernarySet n 1 := by
  have hbw : IsBoundedWidthAntichain 2 n 1 (modSumLayer 2 n 3 r.val) :=
    isBoundedWidthAntichain_modSumLayer 2 n 1 r.val
  have hcard_r : #(modSumLayer 2 n 3 r.val) = 3 ^ (n - 1) := card_modSumLayer_one hn r.val
  have hcard_opt : #(optimalTernarySet n 1) = 3 ^ (n - 1) := by
    rw [optimalTernarySet_def]
    exact card_modSumLayer_one hn n
  refine ⟨hbw, hcard_r.trans hcard_opt.symm, hcard_r, fun heq ↦ ?_⟩
  have hpos : 0 < #(modSumLayer 2 n 3 r.val) := by
    rw [hcard_r]
    exact Nat.pow_pos (by decide)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hx_opt : x ∈ optimalTernarySet n 1 := heq ▸ hx
  rw [mem_modSumLayer] at hx
  rw [mem_optimalTernarySet] at hx_opt
  have hmod : r.val % 3 = r.val := Nat.mod_eq_of_lt r.isLt
  exact hr (hmod.symm.trans (hx.symm.trans hx_opt))

/-- Concrete counterexample at $n = 2, k = 1$ showing that `optimalTernarySet 2 1` is not the
unique maximum-size subset of $\{0, 1, 2\}^2$ satisfying `IsBoundedWidthAntichain 2 2 1`:
`modSumLayer 2 2 3 0` also satisfies `IsBoundedWidthAntichain 2 2 1` and achieves the maximum
size `3`, while `modSumLayer 2 2 3 0 ≠ optimalTernarySet 2 1`. -/
theorem counterexample_main_theorem_unique_k_eq_one :
    IsBoundedWidthAntichain 2 2 1 (modSumLayer 2 2 3 0) ∧
      IsBoundedWidthAntichain 2 2 1 (optimalTernarySet 2 1) ∧
      #(modSumLayer 2 2 3 0) = 3 ∧
      #(optimalTernarySet 2 1) = 3 ∧
      (∀ A : Finset (Fin 2 → Fin 3), IsBoundedWidthAntichain 2 2 1 A → #A ≤ 3) ∧
      modSumLayer 2 2 3 0 ≠ optimalTernarySet 2 1 := by
  obtain ⟨hbw, hceq, hc3, hne⟩ :=
    modSumLayer_ternary_one_ne_optimalTernarySet (n := 2) (by decide) (0 : Fin 3) (by decide)
  exact ⟨hbw, optimalTernarySet_isBoundedWidthAntichain 2 1, hc3, hceq.symm.trans hc3,
    fun A hA ↦ card_le_of_isBoundedWidthAntichain_one (n := 2) (by decide) hA, hne⟩

/-! ### The $n / 2 \le k \le n$ regime via products of symmetric chain decompositions -/

/-- If `C` is a chain in `α`, `D` is a chain in `β`, and `S ⊆ α × β` contains no two distinct
comparable elements sharing a first coordinate in `C` or sharing a second coordinate in `D`,
then `#(S ∩ (C ×ˢ D)) ≤ min #C #D`. -/
theorem card_inter_product_le_min_of_isChain {α β : Type*} [PartialOrder α] [PartialOrder β]
    [DecidableEq α] [DecidableEq β] {C : Finset α} {D : Finset β}
    (hC : IsChain (· ≤ ·) (C : Set α)) (hD : IsChain (· ≤ ·) (D : Set β))
    {S : Finset (α × β)}
    (hRight : ∀ x ∈ C, ∀ y₁ ∈ D, ∀ y₂ ∈ D,
      (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ ≤ y₂ → y₁ = y₂)
    (hLeft : ∀ y ∈ D, ∀ x₁ ∈ C, ∀ x₂ ∈ C,
      (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ ≤ x₂ → x₁ = x₂) :
    #(S ∩ (C ×ˢ D)) ≤ min #C #D := by
  refine le_min ?_ ?_
  · have hinj₁ : ((S ∩ (C ×ˢ D) : Finset (α × β)) : Set (α × β)).InjOn Prod.fst := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_product] at hp₁ hp₂
      rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
      dsimp only at heq; subst heq
      rcases eq_or_ne y₁ y₂ with rfl | hne
      · rfl
      · rcases hD hp₁.2.2 hp₂.2.2 hne with hle | hle
        · exact Prod.ext rfl (hRight x₁ hp₁.2.1 y₁ hp₁.2.2 y₂ hp₂.2.2 hp₁.1 hp₂.1 hle)
        · exact Prod.ext rfl (hRight x₁ hp₁.2.1 y₂ hp₂.2.2 y₁ hp₁.2.2 hp₂.1 hp₁.1 hle).symm
    have hsub₁ : (S ∩ (C ×ˢ D)).image Prod.fst ⊆ C := fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).1
    exact (Finset.card_image_of_injOn hinj₁).symm.trans_le (Finset.card_le_card hsub₁)
  · have hinj₂ : ((S ∩ (C ×ˢ D) : Finset (α × β)) : Set (α × β)).InjOn Prod.snd := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_product] at hp₁ hp₂
      rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
      dsimp only at heq; subst heq
      rcases eq_or_ne x₁ x₂ with rfl | hne
      · rfl
      · rcases hC hp₁.2.1 hp₂.2.1 hne with hle | hle
        · exact Prod.ext (hLeft y₁ hp₁.2.2 x₁ hp₁.2.1 x₂ hp₂.2.1 hp₁.1 hp₂.1 hle) rfl
        · exact Prod.ext (hLeft y₁ hp₁.2.2 x₂ hp₂.2.1 x₁ hp₁.2.1 hp₂.1 hp₁.1 hle).symm rfl
    have hsub₂ : (S ∩ (C ×ˢ D)).image Prod.snd ⊆ D := fun y hy ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).2
    exact (Finset.card_image_of_injOn hinj₂).symm.trans_le (Finset.card_le_card hsub₂)

private lemma card_middleRank_inter_eq_left_of_le {α β : Type*}
    [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρα : α → ℕ} {ρβ : β → ℕ} {N₁ N₂ M : ℕ}
    {C : Finset α} {D : Finset β}
    (hC : Order.IsSymmetricChain ρα N₁ C) (hD : Order.IsSymmetricChain ρβ N₂ D)
    (hM₁ : 2 * M ≤ N₁ + N₂) (hM₂ : N₁ + N₂ ≤ 2 * M + 1) (hle : #C ≤ #D) :
    #((Order.rankLayer (fun p : α × β ↦ ρα p.1 + ρβ p.2) M) ∩ (C ×ˢ D)) = #C := by
  have h2C := hC.two_mul_chainMinRank_le
  have hcC := hC.card_eq
  have h2D := hD.two_mul_chainMinRank_le
  have hcD := hD.card_eq
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).1) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
    have hx_eq : x₁ = x₂ := heq
    subst hx_eq
    have hr₁ := (Finset.mem_inter.mp hp₁).1
    have hr₂ := (Finset.mem_inter.mp hp₂).1
    rw [Order.mem_rankLayer_iff] at hr₁ hr₂
    change ρα x₁ + ρβ y₁ = M at hr₁
    change ρα x₁ + ρβ y₂ = M at hr₂
    have hy₁ : y₁ ∈ D := (Finset.mem_product.mp (Finset.mem_inter.mp hp₁).2).2
    have hy₂ : y₂ ∈ D := (Finset.mem_product.mp (Finset.mem_inter.mp hp₂).2).2
    have hy_eq : ρβ y₁ = ρβ y₂ := by omega
    exact Prod.ext rfl (hD.injOn hy₁ hy₂ hy_eq)
  · intro x hxC
    have hx_rk := hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρα hxC)
    have hd₁ : Order.chainMinRank ρβ D ≤ M - ρα x := by omega
    have hd₂ : M - ρα x ≤ N₂ - Order.chainMinRank ρβ D := by omega
    obtain ⟨y, ⟨hyD, hyrk⟩, _⟩ := hD.existsUnique_mem_rank hd₁ hd₂
    refine ⟨(x, y), Finset.mem_inter.mpr ⟨Order.mem_rankLayer_iff.mpr ?_,
      Finset.mem_product.mpr ⟨hxC, hyD⟩⟩, rfl⟩
    dsimp only; omega

/-- For any symmetric chain `C` of `(α, ρα, N₁)` and any symmetric chain `D` of `(β, ρβ, N₂)`,
the middle rank layer `{p : α × β | ρα p.1 + ρβ p.2 = (N₁ + N₂) / 2}` intersects `C ×ˢ D` in
exactly `min #C #D` elements. -/
theorem card_middleRank_inter_symmChain_prod_eq_min {α β : Type*}
    [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρα : α → ℕ} {ρβ : β → ℕ} {N₁ N₂ : ℕ}
    {C : Finset α} {D : Finset β}
    (hC : Order.IsSymmetricChain ρα N₁ C) (hD : Order.IsSymmetricChain ρβ N₂ D) :
    #((Order.rankLayer (fun p : α × β ↦ ρα p.1 + ρβ p.2) ((N₁ + N₂) / 2)) ∩ (C ×ˢ D)) =
      min #C #D := by
  rcases le_total #C #D with hle | hle
  · rw [min_eq_left hle]
    exact card_middleRank_inter_eq_left_of_le hC hD (by omega) (by omega) hle
  · rw [min_eq_right hle]
    have hswap := card_middleRank_inter_eq_left_of_le hD hC
      (M := (N₁ + N₂) / 2) (by omega) (by omega) hle
    refine (Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_).trans hswap
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_inter, Order.mem_rankLayer_iff, Finset.mem_product] at hp ⊢
      exact ⟨by dsimp only at hp ⊢; omega, hp.2.2, hp.2.1⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨y, x⟩ hq
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_inter, Order.mem_rankLayer_iff, Finset.mem_product] at hq ⊢
      exact ⟨by dsimp only at hq ⊢; omega, hq.2.2, hq.2.1⟩

private lemma card_eq_sum_inter_symmChainDecomp_prod {α β : Type*}
    [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρα : α → ℕ} {ρβ : β → ℕ} {N₁ N₂ : ℕ}
    {𝒞 : Finset (Finset α)} {𝒟 : Finset (Finset β)}
    (h𝒞 : Order.IsSymmetricChainDecomp ρα N₁ 𝒞)
    (h𝒟 : Order.IsSymmetricChainDecomp ρβ N₂ 𝒟)
    (S : Finset (α × β)) :
    #S = ∑ pq ∈ 𝒞 ×ˢ 𝒟, #(S ∩ (pq.1 ×ˢ pq.2)) := by
  have hpart : S = (𝒞 ×ˢ 𝒟).biUnion fun pq ↦ S ∩ (pq.1 ×ˢ pq.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_inter]
    refine ⟨fun hxy ↦ ?_, fun ⟨_, _, hxy, _⟩ ↦ hxy⟩
    obtain ⟨C, ⟨hC, hxC⟩, _⟩ := h𝒞.existsUnique_mem x
    obtain ⟨D, ⟨hD, hyD⟩, _⟩ := h𝒟.existsUnique_mem y
    exact ⟨(C, D), ⟨hC, hD⟩, hxy, hxC, hyD⟩
  have hdisj : ((𝒞 ×ˢ 𝒟 : Finset _) : Set _).PairwiseDisjoint
      fun pq : Finset α × Finset β ↦ S ∩ (pq.1 ×ˢ pq.2) := by
    intro pq₁ hpq₁ pq₂ hpq₂ hne
    rw [Finset.mem_coe, Finset.mem_product] at hpq₁ hpq₂
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_inter, Finset.mem_product] at hz₁ hz₂
    rcases eq_or_ne pq₁.1 pq₂.1 with heq₁ | hne₁
    · have hne₂ : pq₁.2 ≠ pq₂.2 := fun heq₂ ↦ hne (Prod.ext heq₁ heq₂)
      exact Finset.disjoint_left.mp (h𝒟.pairwiseDisjoint hpq₁.2 hpq₂.2 hne₂)
        hz₁.2.2 hz₂.2.2
    · exact Finset.disjoint_left.mp (h𝒞.pairwiseDisjoint hpq₁.1 hpq₂.1 hne₁)
        hz₁.2.1 hz₂.2.1
  conv_lhs => rw [hpart]
  exact Finset.card_biUnion hdisj

/-- Summing intersections over the product `𝒞 ×ˢ 𝒟` of symmetric chain decompositions `𝒞` of
`(α, ρα, N₁)` and `𝒟` of `(β, ρβ, N₂)` yields the four-step chain
`#S = ∑ |S ∩ (C × D)| ≤ ∑ min(#C, #D) = ∑ |B ∩ (C × D)| = #B` for any slice-antichain
`S ⊆ α × β` and the middle rank layer
`B = Order.rankLayer (fun p ↦ ρα p.1 + ρβ p.2) ((N₁ + N₂) / 2)`. -/
theorem symmChainDecomp_prod_card_eq_and_le {α β : Type*}
    [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρα : α → ℕ} {ρβ : β → ℕ} {N₁ N₂ : ℕ}
    {𝒞 : Finset (Finset α)} {𝒟 : Finset (Finset β)}
    (h𝒞 : Order.IsSymmetricChainDecomp ρα N₁ 𝒞)
    (h𝒟 : Order.IsSymmetricChainDecomp ρβ N₂ 𝒟)
    {S : Finset (α × β)}
    (hRight : ∀ x y₁ y₂, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ ≤ y₂ → y₁ = y₂)
    (hLeft : ∀ y x₁ x₂, (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ ≤ x₂ → x₁ = x₂) :
    let B := Order.rankLayer (fun p : α × β ↦ ρα p.1 + ρβ p.2) ((N₁ + N₂) / 2);
    #S = (∑ pq ∈ 𝒞 ×ˢ 𝒟, #(S ∩ (pq.1 ×ˢ pq.2))) ∧
      (∑ pq ∈ 𝒞 ×ˢ 𝒟, #(S ∩ (pq.1 ×ˢ pq.2))) ≤ (∑ pq ∈ 𝒞 ×ˢ 𝒟, min #pq.1 #pq.2) ∧
      (∑ pq ∈ 𝒞 ×ˢ 𝒟, min #pq.1 #pq.2) = (∑ pq ∈ 𝒞 ×ˢ 𝒟, #(B ∩ (pq.1 ×ˢ pq.2))) ∧
      (∑ pq ∈ 𝒞 ×ˢ 𝒟, #(B ∩ (pq.1 ×ˢ pq.2))) = #B := by
  refine ⟨card_eq_sum_inter_symmChainDecomp_prod h𝒞 h𝒟 S,
    Finset.sum_le_sum fun pq hpq ↦ ?_,
    Finset.sum_congr rfl fun pq hpq ↦ ?_,
    (card_eq_sum_inter_symmChainDecomp_prod h𝒞 h𝒟 _).symm⟩
  · rw [Finset.mem_product] at hpq
    exact card_inter_product_le_min_of_isChain
      (h𝒞.isSymmetricChain hpq.1).isChain
      (h𝒟.isSymmetricChain hpq.2).isChain
      (fun x _ y₁ _ y₂ _ ↦ hRight x y₁ y₂)
      (fun y _ x₁ _ x₂ _ ↦ hLeft y x₁ x₂)
  · rw [Finset.mem_product] at hpq
    exact (card_middleRank_inter_symmChain_prod_eq_min
      (h𝒞.isSymmetricChain hpq.1) (h𝒟.isSymmetricChain hpq.2)).symm

private def finHalfSplitEquiv (n : ℕ) : Fin (n / 2) ⊕ Fin (n - n / 2) ≃ Fin n where
  toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨n / 2 + j.val, by omega⟩)
  invFun k :=
    if h : k.val < n / 2 then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - n / 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.isLt]
    · have hnot : ¬ (n / 2 + j.val < n / 2) := by omega
      simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext (by dsimp only; omega)
  right_inv k := by
    by_cases h : k.val < n / 2
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (by dsimp only; omega)

private lemma sum_fin_eq_add_half_split (n : ℕ) (f : Fin n → ℕ) :
    ∑ k : Fin n, f k =
      (∑ i : Fin (n / 2), f ⟨i.val, by omega⟩) +
        (∑ j : Fin (n - n / 2), f ⟨n / 2 + j.val, by omega⟩) := by
  have heq := Fintype.sum_equiv (finHalfSplitEquiv n)
    (fun s ↦ f (finHalfSplitEquiv n s)) f (fun _ ↦ rfl)
  rw [← heq, Fintype.sum_sum_type]
  rfl

private lemma dep_fin_val_congr {κ : Type*} {s : κ → ℕ} (f : (j : κ) → Fin (s j))
    {j₁ j₂ : κ} (h : j₁ = j₂) : (f j₁).val = (f j₂).val := by
  subst h; rfl

private def cuboidHalfSplitOrderIso {n : ℕ} (d : Fin n → ℕ) :
    (((i : Fin (n / 2)) → Fin (d ⟨i.val, by omega⟩ + 1)) ×
      ((j : Fin (n - n / 2)) → Fin (d ⟨n / 2 + j.val, by omega⟩ + 1))) ≃o
      ((k : Fin n) → Fin (d k + 1)) where
  toFun p k :=
    if h : k.val < n / 2 then
      ⟨(p.1 ⟨k.val, h⟩).val, (p.1 ⟨k.val, h⟩).isLt⟩
    else
      ⟨(p.2 ⟨k.val - n / 2, by omega⟩).val, by
        have hj := (p.2 ⟨k.val - n / 2, by omega⟩).isLt
        have hk : (⟨n / 2 + (k.val - n / 2), by omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp only; omega)
        exact hj.trans_eq (congrArg (fun m ↦ d m + 1) hk)⟩
  invFun z :=
    (fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨n / 2 + j.val, by omega⟩)
  left_inv p := by
    ext i
    · dsimp only
      simp only [i.isLt, ↓reduceDIte]
    · dsimp only
      have hnot : ¬ (n / 2 + i.val < n / 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hi : (⟨n / 2 + i.val - n / 2, by omega⟩ : Fin (n - n / 2)) = i :=
        Fin.ext (by dsimp only; omega)
      exact dep_fin_val_congr p.2 hi
  right_inv z := by
    ext k
    dsimp only
    by_cases h : k.val < n / 2
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hk : (⟨n / 2 + (k.val - n / 2), by omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp only; omega)
      exact dep_fin_val_congr z hk
  map_rel_iff' {p q} := by
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
    · have hk := Fin.val_le_of_le (h ⟨i.val, by omega⟩)
      simpa [i.isLt] using hk
    · have hk := Fin.val_le_of_le (h ⟨n / 2 + j.val, by omega⟩)
      have hnot : ¬ (n / 2 + j.val < n / 2) := by omega
      have hj : (⟨n / 2 + j.val - n / 2, by omega⟩ : Fin (n - n / 2)) = j :=
        Fin.ext (by dsimp only; omega)
      simp only [Equiv.coe_fn_mk, hnot, ↓reduceDIte] at hk
      rw [dep_fin_val_congr p.2 hj, dep_fin_val_congr q.2 hj] at hk
      exact hk
    · by_cases hk : k.val < n / 2
      · simpa [hk] using Fin.val_le_of_le (h₁ ⟨k.val, hk⟩)
      · simpa [hk] using Fin.val_le_of_le (h₂ ⟨k.val - n / 2, by omega⟩)

private lemma chainProdRank_cuboidHalfSplitOrderIso {n : ℕ} (d : Fin n → ℕ)
    (p : ((i : Fin (n / 2)) → Fin (d ⟨i.val, by omega⟩ + 1)) ×
      ((j : Fin (n - n / 2)) → Fin (d ⟨n / 2 + j.val, by omega⟩ + 1))) :
    Order.chainProdRank d (cuboidHalfSplitOrderIso d p) =
      Order.chainProdRank (fun i : Fin (n / 2) ↦ d ⟨i.val, by omega⟩) p.1 +
        Order.chainProdRank (fun j : Fin (n - n / 2) ↦ d ⟨n / 2 + j.val, by omega⟩) p.2 := by
  rw [Order.chainProdRank_def, Order.chainProdRank_def, Order.chainProdRank_def,
    sum_fin_eq_add_half_split n]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp [cuboidHalfSplitOrderIso, i.isLt]
  · have hnot : ¬ (n / 2 + j.val < n / 2) := by omega
    have hj : (⟨n / 2 + j.val - n / 2, by omega⟩ : Fin (n - n / 2)) = j :=
      Fin.ext (by dsimp only; omega)
    simp only [cuboidHalfSplitOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
    exact dep_fin_val_congr p.2 hj

/-- Every single rank layer `Order.rankLayer (Order.chainProdRank d) m` of a finite cuboid is an
antichain under `≤`, and therefore satisfies `IsCuboidBoundedWidthAntichain d k` for every
`k : ℕ`. -/
theorem isCuboidBoundedWidthAntichain_rankLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (k m : ℕ) :
    IsCuboidBoundedWidthAntichain d k (Order.rankLayer (Order.chainProdRank d) m) := by
  rw [isCuboidBoundedWidthAntichain_iff]
  have hant := Order.isAntichain_rankLayer
    (fun _ _ h ↦ Order.chainProdRank_strictMono d h) m
  exact fun x hx y hy hne hxy ↦ (hant hx hy hne hxy).elim

/-- **Symmetric-Chain-Product Optimality for $n / 2 \le k$ on Cuboids**: when `n ≤ 2 * k`,
splitting the cuboid `(i : Fin n) → Fin (d i + 1)` into $X \times Y$ on the first `n / 2` and
remaining `n - n / 2` coordinates and decomposing $X$ and $Y$ into symmetric chains shows that
every subset `A` satisfying `IsCuboidBoundedWidthAntichain d k A` has cardinality at most
`#(Order.rankLayer (Order.chainProdRank d) ((∑ i, d i) / 2))`. -/
theorem card_le_middle_rankLayer_of_isCuboidBoundedWidthAntichain {n k : ℕ} (hnk : n ≤ 2 * k)
    (d : Fin n → ℕ) {A : Finset ((i : Fin n) → Fin (d i + 1))}
    (hA : IsCuboidBoundedWidthAntichain d k A) :
    #A ≤ #(Order.rankLayer (Order.chainProdRank d) ((∑ i, d i) / 2)) := by
  let d₁ : Fin (n / 2) → ℕ := fun i ↦ d ⟨i.val, by omega⟩
  let d₂ : Fin (n - n / 2) → ℕ := fun j ↦ d ⟨n / 2 + j.val, by omega⟩
  let e := cuboidHalfSplitOrderIso d
  let ρ₁ := Order.chainProdRank d₁
  let ρ₂ := Order.chainProdRank d₂
  let N₁ := ∑ i : Fin (n / 2), d₁ i
  let N₂ := ∑ j : Fin (n - n / 2), d₂ j
  have hN : ∑ k : Fin n, d k = N₁ + N₂ := sum_fin_eq_add_half_split n d
  obtain ⟨𝒞, h𝒞⟩ := Order.exists_isSymmetricChainDecomp_chainProd d₁
  obtain ⟨𝒟, h𝒟⟩ := Order.exists_isSymmetricChainDecomp_chainProd d₂
  let A' := A.map e.symm.toEquiv.toEmbedding
  let B' := Order.rankLayer
    (fun p : ((i : Fin (n / 2)) → Fin (d₁ i + 1)) ×
        ((j : Fin (n - n / 2)) → Fin (d₂ j + 1)) ↦ ρ₁ p.1 + ρ₂ p.2)
    ((N₁ + N₂) / 2)
  have hRight : ∀ x, ∀ y₁ y₂, (x, y₁) ∈ A' → (x, y₂) ∈ A' → y₁ ≤ y₂ → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂ hle
    by_contra hne
    have hz₁ : e (x, y₁) ∈ A := by
      obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h₁
      exact (e.eq_symm_apply.mp heq.symm) ▸ hz
    have hz₂ : e (x, y₂) ∈ A := by
      obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h₂
      exact (e.eq_symm_apply.mp heq.symm) ▸ hz
    have hzne : e (x, y₁) ≠ e (x, y₂) := fun heq ↦ hne (Prod.mk.inj (e.injective heq)).2
    have hzle : e (x, y₁) ≤ e (x, y₂) := e.map_rel_iff.mpr ⟨le_rfl, hle⟩
    have hgt := isCuboidBoundedWidthAntichain_iff.mp hA _ hz₁ _ hz₂ hzne hzle
    have hcnt : #(Finset.univ.filter fun m : Fin n ↦ e (x, y₁) m < e (x, y₂) m) ≤
        n - n / 2 := by
      rw [Finset.card_filter, sum_fin_eq_add_half_split n]
      have hzero : (∑ i : Fin (n / 2),
          if e (x, y₁) ⟨i.val, by omega⟩ < e (x, y₂) ⟨i.val, by omega⟩ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have heq : e (x, y₁) ⟨i.val, by omega⟩ = e (x, y₂) ⟨i.val, by omega⟩ := by
            ext; simp [e, cuboidHalfSplitOrderIso, i.isLt]
          simp [heq]
      have hle₂ : (∑ j : Fin (n - n / 2),
          if e (x, y₁) ⟨n / 2 + j.val, by omega⟩ <
            e (x, y₂) ⟨n / 2 + j.val, by omega⟩ then 1 else 0) ≤ n - n / 2 := by
        calc _ ≤ ∑ _j : Fin (n - n / 2), 1 :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
          _ = n - n / 2 := by simp
      omega
    omega
  have hLeft : ∀ y, ∀ x₁ x₂, (x₁, y) ∈ A' → (x₂, y) ∈ A' → x₁ ≤ x₂ → x₁ = x₂ := by
    intro y x₁ x₂ h₁ h₂ hle
    by_contra hne
    have hz₁ : e (x₁, y) ∈ A := by
      obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h₁
      exact (e.eq_symm_apply.mp heq.symm) ▸ hz
    have hz₂ : e (x₂, y) ∈ A := by
      obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h₂
      exact (e.eq_symm_apply.mp heq.symm) ▸ hz
    have hzne : e (x₁, y) ≠ e (x₂, y) := fun heq ↦ hne (Prod.mk.inj (e.injective heq)).1
    have hzle : e (x₁, y) ≤ e (x₂, y) := e.map_rel_iff.mpr ⟨hle, le_rfl⟩
    have hgt := isCuboidBoundedWidthAntichain_iff.mp hA _ hz₁ _ hz₂ hzne hzle
    have hcnt : #(Finset.univ.filter fun m : Fin n ↦ e (x₁, y) m < e (x₂, y) m) ≤ n / 2 := by
      rw [Finset.card_filter, sum_fin_eq_add_half_split n]
      have hle₁ : (∑ i : Fin (n / 2),
          if e (x₁, y) ⟨i.val, by omega⟩ < e (x₂, y) ⟨i.val, by omega⟩ then 1 else 0) ≤
            n / 2 := by
        calc _ ≤ ∑ _i : Fin (n / 2), 1 :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
          _ = n / 2 := by simp
      have hzero : (∑ j : Fin (n - n / 2),
          if e (x₁, y) ⟨n / 2 + j.val, by omega⟩ <
            e (x₂, y) ⟨n / 2 + j.val, by omega⟩ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hnot : ¬ (n / 2 + j.val < n / 2) := by omega
          have heq : e (x₁, y) ⟨n / 2 + j.val, by omega⟩ =
              e (x₂, y) ⟨n / 2 + j.val, by omega⟩ := by
            ext; simp [e, cuboidHalfSplitOrderIso, hnot]
          simp [heq]
      omega
    omega
  have hB_card : #B' = #(Order.rankLayer (Order.chainProdRank d) ((∑ i, d i) / 2)) := by
    rw [hN]
    refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro p hp
      rw [Order.mem_rankLayer_iff] at hp ⊢
      exact (chainProdRank_cuboidHalfSplitOrderIso d p).trans hp
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [Order.mem_rankLayer_iff] at hz ⊢
      have hrk := chainProdRank_cuboidHalfSplitOrderIso d (e.symm z)
      rw [e.apply_symm_apply z] at hrk
      exact hrk.symm.trans hz
  calc #A = #A' := (Finset.card_map _).symm
    _ = ∑ pq ∈ 𝒞 ×ˢ 𝒟, #(A' ∩ (pq.1 ×ˢ pq.2)) :=
        card_eq_sum_inter_symmChainDecomp_prod h𝒞 h𝒟 A'
    _ ≤ ∑ pq ∈ 𝒞 ×ˢ 𝒟, min #pq.1 #pq.2 :=
        Finset.sum_le_sum fun pq hpq ↦ by
          rw [Finset.mem_product] at hpq
          exact card_inter_product_le_min_of_isChain
            (h𝒞.isSymmetricChain hpq.1).isChain
            (h𝒟.isSymmetricChain hpq.2).isChain
            (fun x _ y₁ _ y₂ _ ↦ hRight x y₁ y₂)
            (fun y _ x₁ _ x₂ _ ↦ hLeft y x₁ x₂)
    _ = ∑ pq ∈ 𝒞 ×ˢ 𝒟, #(B' ∩ (pq.1 ×ˢ pq.2)) :=
        Finset.sum_congr rfl fun pq hpq ↦ by
          rw [Finset.mem_product] at hpq
          exact (card_middleRank_inter_symmChain_prod_eq_min
            (h𝒞.isSymmetricChain hpq.1) (h𝒟.isSymmetricChain hpq.2)).symm
    _ = #B' := (card_eq_sum_inter_symmChainDecomp_prod h𝒞 h𝒟 B').symm
    _ = #(Order.rankLayer (Order.chainProdRank d) ((∑ i, d i) / 2)) := hB_card

/-- Every single coordinate-sum layer `cubeLayer d n m` in $\{0, \dots, d\}^n$ satisfies
`IsBoundedWidthAntichain d n k` for every `k : ℕ`. -/
theorem isBoundedWidthAntichain_cubeLayer (d n k m : ℕ) :
    IsBoundedWidthAntichain d n k (cubeLayer d n m) := by
  rw [isBoundedWidthAntichain_iff_isCuboidBoundedWidthAntichain, cubeLayer_eq_rankLayer]
  exact isCuboidBoundedWidthAntichain_rankLayer (fun _ : Fin n ↦ d) k m

/-- On the uniform cube $\{0, \dots, d\}^n$, whenever `n ≤ 2 * k` ($n / 2 \le k$), every subset
`A` satisfying `IsBoundedWidthAntichain d n k A` has cardinality at most that of the middle
layer `cubeLayer d n (d * n / 2)`. -/
theorem card_le_middle_cubeLayer_of_two_mul_ge {d n k : ℕ} (hnk : n ≤ 2 * k)
    {A : Finset (Fin n → Fin (d + 1))} (hA : IsBoundedWidthAntichain d n k A) :
    #A ≤ #(cubeLayer d n (d * n / 2)) := by
  rw [isBoundedWidthAntichain_iff_isCuboidBoundedWidthAntichain] at hA
  have hle := card_le_middle_rankLayer_of_isCuboidBoundedWidthAntichain hnk
    (fun _ : Fin n ↦ d) hA
  have hsum : (∑ _i : Fin n, d) = d * n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  rwa [hsum, ← cubeLayer_eq_rankLayer] at hle

/-! ### Katona's theorem, Katona's bounded-length chain lemma, and the $\ell_1$ problem -/

private lemma sum_abs_sub_eq_of_le {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {x y : (i : ι) → Fin (d i + 1)} (hxy : x ≤ y) :
    (∑ i : ι, |((x i).val : ℤ) - ((y i).val : ℤ)|) =
      (Order.chainProdRank d y : ℤ) - (Order.chainProdRank d x : ℤ) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      |((x i).val : ℤ) - ((y i).val : ℤ)| = ((y i).val : ℤ) - ((x i).val : ℤ) := by
    intro i _
    have hle : ((x i).val : ℤ) ≤ ((y i).val : ℤ) :=
      Int.ofNat_le.mpr (Fin.val_le_of_le (hxy i))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Order.chainProdRank_def,
    Order.chainProdRank_def, Nat.cast_sum, Nat.cast_sum]

/-- On any finite cuboid, `IsCuboidBoundedL1Antichain d k A` is equivalent to requiring
`k + 1 ≤ Order.chainProdRank d y - Order.chainProdRank d x` for all distinct comparable
`x, y ∈ A` with `x ≤ y`. -/
theorem isCuboidBoundedL1Antichain_iff_le_sub_chainProdRank {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {k : ℕ} {A : Finset ((i : ι) → Fin (d i + 1))} :
    IsCuboidBoundedL1Antichain d k A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y →
        k + 1 ≤ Order.chainProdRank d y - Order.chainProdRank d x := by
  rw [isCuboidBoundedL1Antichain_iff]
  refine ⟨fun hA x hx y hy hne hxy ↦ ?_, fun hA x hx y hy hne hxy ↦ ?_⟩
  · have hgt := hA x hx y hy hne hxy
    rw [sum_abs_sub_eq_of_le hxy] at hgt
    have hmono := Order.chainProdRank_mono d hxy
    omega
  · have hge := hA x hx y hy hne hxy
    rw [sum_abs_sub_eq_of_le hxy]
    have hmono := Order.chainProdRank_mono d hxy
    omega

/-- At $d = 1$ (on $\{0, 1\}^n$), the bounded-$\ell_1$-difference antichain condition and the
bounded-width antichain condition are identical. -/
theorem isCuboidBoundedL1Antichain_iff_isBoundedWidthAntichain_bool {n k : ℕ}
    {A : Finset (Fin n → Fin 2)} :
    IsCuboidBoundedL1Antichain (fun _ : Fin n ↦ 1) k A ↔
      IsBoundedWidthAntichain 1 n k A := by
  rw [isCuboidBoundedL1Antichain_iff_le_sub_chainProdRank, isBoundedWidthAntichain_iff]
  have hdiff_eq : ∀ {x y : Fin n → Fin 2}, x ≤ y →
      Order.chainProdRank (fun _ : Fin n ↦ 1) y -
        Order.chainProdRank (fun _ : Fin n ↦ 1) x = strictDiffCount x y := by
    intro x y hxy
    rw [← coordSum_eq_chainProdRank, ← coordSum_eq_chainProdRank]
    have hle1 := coordSum_sub_le_mul_strictDiffCount hxy
    rw [Nat.one_mul] at hle1
    have hadd : coordSum x + strictDiffCount x y ≤ coordSum y := by
      rw [coordSum_apply, coordSum_apply, strictDiffCount_apply, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := Fin.val_le_of_le (hxy i)
      by_cases hlt : x i < y i
      · have hlt' : (x i).val < (y i).val := Fin.lt_def.mp hlt
        simp only [hlt, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte]; omega
    omega
  refine ⟨fun hA x hx y hy hne hxy ↦ ?_, fun hA x hx y hy hne hxy ↦ ?_⟩
  · have h := hA x hx y hy hne hxy
    rw [hdiff_eq hxy] at h; omega
  · have h := hA x hx y hy hne hxy
    rw [hdiff_eq hxy]; omega

private lemma modChooseIndices_nat_eq_filter_mod (q n r : ℕ) :
    Nat.modChooseIndices q n (r : ℤ) =
      (Finset.range (n + 1)).filter (fun i : ℕ ↦ i % q = r % q) := by
  ext i
  rw [Nat.mem_modChooseIndices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Int.natCast_modEq_iff, Nat.ModEq]

/-- **Katona's Subset-Difference Upper Bound**: any family `𝒜` of subsets of `Fin n` containing
no distinct pair `X ⊆ Y` with `#(Y \ X) ≤ k` satisfies
`#𝒜 ≤ Nat.modChooseSum (k + 1) n (n / 2 : ℕ)`. -/
theorem katona_theorem_card_le (n k : ℕ) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → X ⊆ Y → k < #(Y \ X)) :
    #𝒜 ≤ Nat.modChooseSum (k + 1) n (n / 2 : ℕ) := by
  have hle := Order.card_le_sum_choose_mod_of_sdiff_gt k h𝒜
  rw [Fintype.card_fin] at hle
  rwa [Nat.modChooseSum_def, modChooseIndices_nat_eq_filter_mod]

/-- The modular cardinality layer `{X : Finset (Fin n) | #X % (k + 1) = (n / 2) % (k + 1)}`
satisfies Katona's subset-difference condition and has exact size
`Nat.modChooseSum (k + 1) n (n / 2 : ℕ)`. -/
theorem katona_theorem_modRankLayer (n k : ℕ) :
    (∀ X ∈ Order.modRankLayer (Finset.card : Finset (Fin n) → ℕ) (k + 1) (n / 2),
      ∀ Y ∈ Order.modRankLayer (Finset.card : Finset (Fin n) → ℕ) (k + 1) (n / 2),
        X ≠ Y → X ⊆ Y → k < #(Y \ X)) ∧
      #(Order.modRankLayer (Finset.card : Finset (Fin n) → ℕ) (k + 1) (n / 2)) =
        Nat.modChooseSum (k + 1) n (n / 2 : ℕ) := by
  refine ⟨fun X hX Y hY hne hXY ↦ ?_, ?_⟩
  · have hgap := Order.le_sub_rank_of_mem_modRankLayer
      (fun _ _ h ↦ Finset.card_lt_card h) (k + 1) (n / 2) hX hY hne hXY
    rw [← Finset.card_sdiff_of_subset hXY] at hgap
    omega
  · rw [Order.card_modRankLayer_eq_sum_card_rankLayer
      (fun X : Finset (Fin n) ↦ (Finset.card_le_univ X).trans_eq (Fintype.card_fin n)),
      Nat.modChooseSum_def, modChooseIndices_nat_eq_filter_mod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : Order.rankLayer (Finset.card : Finset (Fin n) → ℕ) i =
        Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
      ext X; simp [Order.mem_rankLayer_iff, Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Katona's Theorem on `Finset (Fin n)`**: the maximum cardinality of a family
`𝒜 ⊆ 2^[n]` with no distinct `X ⊆ Y` in `𝒜` satisfying `#(Y \ X) ≤ k` is exactly
`Nat.modChooseSum (k + 1) n (n / 2 : ℕ)`. -/
theorem katona_theorem (n k : ℕ) :
    (∀ 𝒜 : Finset (Finset (Fin n)),
        (∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → X ⊆ Y → k < #(Y \ X)) →
          #𝒜 ≤ Nat.modChooseSum (k + 1) n (n / 2 : ℕ)) ∧
      ∃ 𝒜 : Finset (Finset (Fin n)),
        (∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → X ⊆ Y → k < #(Y \ X)) ∧
          #𝒜 = Nat.modChooseSum (k + 1) n (n / 2 : ℕ) :=
  ⟨fun _ h𝒜 ↦ katona_theorem_card_le n k h𝒜,
    ⟨Order.modRankLayer Finset.card (k + 1) (n / 2), katona_theorem_modRankLayer n k⟩⟩

/-- An ordered nonempty tuple $\gamma = (x_1, \dots, x_r)$ in a cuboid
$\prod_j \{0, \dots, d_j\}$ is a unit-$\ell_1$-step chain if $x_1 \le x_2 \le \dots \le x_r$
coordinatewise and $\sum_j |x_{i + 1, j} - x_{i, j}| = 1$ for every consecutive pair. -/
def IsCuboidUnitStepChain {n : ℕ} (d : Fin n → ℕ)
    (γ : List ((i : Fin n) → Fin (d i + 1))) : Prop :=
  γ ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < γ.length),
    γ[i] ≤ γ[i + 1] ∧
      (∑ j : Fin n, |((γ[i + 1] j).val : ℤ) - ((γ[i] j).val : ℤ)|) = 1

/-- Definitional unfolding of `IsCuboidUnitStepChain`. -/
theorem isCuboidUnitStepChain_def {n : ℕ} (d : Fin n → ℕ)
    (γ : List ((i : Fin n) → Fin (d i + 1))) :
    IsCuboidUnitStepChain d γ =
      (γ ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < γ.length),
        γ[i] ≤ γ[i + 1] ∧
          (∑ j : Fin n, |((γ[i + 1] j).val : ℤ) - ((γ[i] j).val : ℤ)|) = 1) := by rfl

/-- Propositional characterization of `IsCuboidUnitStepChain`. -/
@[simp]
theorem isCuboidUnitStepChain_iff {n : ℕ} {d : Fin n → ℕ}
    {γ : List ((i : Fin n) → Fin (d i + 1))} :
    IsCuboidUnitStepChain d γ ↔
      γ ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < γ.length),
        γ[i] ≤ γ[i + 1] ∧
          (∑ j : Fin n, |((γ[i + 1] j).val : ℤ) - ((γ[i] j).val : ℤ)|) = 1 := by rfl

private lemma chainProdRank_getElem_of_isCuboidUnitStepChain {n : ℕ} {d : Fin n → ℕ}
    {γ : List ((i : Fin n) → Fin (d i + 1))} (hγ : IsCuboidUnitStepChain d γ) :
    ∀ (k : ℕ) (hk : k < γ.length),
      Order.chainProdRank d (γ[k]) = Order.chainProdRank d (γ[0]) + k := by
  intro k
  induction k with
  | zero => intro _; exact (Nat.add_zero _).symm
  | succ k ih =>
    intro hk
    obtain ⟨hle, hstep⟩ := hγ.2 k hk
    have hl1 := sum_abs_sub_eq_of_le hle
    have habs : (∑ j : Fin n, |((γ[k + 1] j).val : ℤ) - ((γ[k] j).val : ℤ)|) =
        (∑ j : Fin n, |((γ[k] j).val : ℤ) - ((γ[k + 1] j).val : ℤ)|) :=
      Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
    rw [habs, hl1] at hstep
    have hih := ih (Nat.lt_of_succ_lt hk)
    omega

private lemma image_chainProdRank_of_saturated_nonempty {n : ℕ} (d : Fin n → ℕ)
    {C : Finset ((i : Fin n) → Fin (d i + 1))}
    (hC : Order.IsSaturatedChain (Order.chainProdRank d) C) (hne : C.Nonempty) :
    C.image (Order.chainProdRank d) =
      Finset.Icc (Order.chainMinRank (Order.chainProdRank d) C)
        (Order.chainMinRank (Order.chainProdRank d) C + #C - 1) := by
  obtain ⟨lo, hi, himg⟩ := (Order.isSaturatedChain_iff.mp hC).2.2
  obtain ⟨x, hx⟩ := hne
  have hmem : Order.chainProdRank d x ∈ Finset.Icc lo hi :=
    himg ▸ Finset.mem_image_of_mem _ hx
  have hlo : lo ≤ hi := (Finset.mem_Icc.mp hmem).1.trans (Finset.mem_Icc.mp hmem).2
  have hmin := Order.chainMinRank_eq_of_image_eq hlo himg
  have hcard : #C = hi + 1 - lo := by
    rw [← Finset.card_image_of_injOn hC.injOn, himg, Nat.card_Icc]
  have hpos : 1 ≤ #C := Finset.card_pos.mpr ⟨x, hx⟩
  rw [himg, hmin, show lo + #C - 1 = hi by omega]

private lemma exists_mem_chainProdRank_add {n : ℕ} (d : Fin n → ℕ)
    {C : Finset ((i : Fin n) → Fin (d i + 1))}
    (hC : Order.IsSaturatedChain (Order.chainProdRank d) C) (hne : C.Nonempty) (k : Fin #C) :
    ∃ x ∈ C,
      Order.chainProdRank d x = Order.chainMinRank (Order.chainProdRank d) C + k.val := by
  have himg := image_chainProdRank_of_saturated_nonempty d hC hne
  have hmem : Order.chainMinRank (Order.chainProdRank d) C + k.val ∈
      C.image (Order.chainProdRank d) := by
    rw [himg, Finset.mem_Icc]
    have hk := k.isLt
    omega
  exact Finset.mem_image.mp hmem

private noncomputable def listOfSaturatedCuboidChain {n : ℕ} (d : Fin n → ℕ)
    (C : Finset ((i : Fin n) → Fin (d i + 1)))
    (hC : Order.IsSaturatedChain (Order.chainProdRank d) C) (hne : C.Nonempty) :
    List ((i : Fin n) → Fin (d i + 1)) :=
  List.ofFn fun k : Fin #C ↦ Classical.choose (exists_mem_chainProdRank_add d hC hne k)

private lemma listOfSaturatedCuboidChain_spec {n : ℕ} (d : Fin n → ℕ)
    (C : Finset ((i : Fin n) → Fin (d i + 1)))
    (hC : Order.IsSaturatedChain (Order.chainProdRank d) C) (hne : C.Nonempty) :
    let γ := listOfSaturatedCuboidChain d C hC hne
    γ.length = #C ∧ γ.Nodup ∧ γ.toFinset = C ∧ IsCuboidUnitStepChain d γ ∧
      ∀ hne' : γ ≠ [],
        Order.chainProdRank d (γ.head hne') + Order.chainProdRank d (γ.getLast hne') =
          2 * Order.chainMinRank (Order.chainProdRank d) C + #C - 1 := by
  have himg := image_chainProdRank_of_saturated_nonempty d hC hne
  have hpos : 1 ≤ #C := Finset.card_pos.mpr hne
  let γ := listOfSaturatedCuboidChain d C hC hne
  have hlen : γ.length = #C := List.length_ofFn
  have hget : ∀ (k : ℕ) (hk : k < γ.length), γ[k] ∈ C ∧
      Order.chainProdRank d (γ[k]) = Order.chainMinRank (Order.chainProdRank d) C + k := by
    intro k hk
    have hspec := Classical.choose_spec
      (exists_mem_chainProdRank_add d hC hne ⟨k, hlen ▸ hk⟩)
    simpa [γ, listOfSaturatedCuboidChain] using hspec
  have hnodup : γ.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hrk_i := (hget i.val i.isLt).2
    have hrk_j := (hget j.val j.isLt).2
    have heq : Order.chainProdRank d (γ[i.val]) = Order.chainProdRank d (γ[j.val]) :=
      congrArg (Order.chainProdRank d) hij
    exact Fin.ext (by omega)
  have hfin : γ.toFinset = C := by
    ext x
    rw [List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨fun ⟨k, hk, hxk⟩ ↦ hxk ▸ (hget k hk).1, fun hxC ↦ ?_⟩
    have hx_rk := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem _ hxC)
    let idx : ℕ := Order.chainProdRank d x - Order.chainMinRank (Order.chainProdRank d) C
    have hidx_lt : idx < γ.length := by omega
    obtain ⟨hmem_idx, hrk_idx⟩ := hget idx hidx_lt
    exact ⟨idx, hidx_lt, hC.injOn hmem_idx hxC (by omega)⟩
  have hunit : IsCuboidUnitStepChain d γ := by
    refine ⟨List.ne_nil_of_length_pos (by omega), fun i hi ↦ ?_⟩
    obtain ⟨hmem_i, hrk_i⟩ := hget i (Nat.lt_of_succ_lt hi)
    obtain ⟨hmem_s, hrk_s⟩ := hget (i + 1) hi
    have hne_step : γ[i] ≠ γ[i + 1] := fun heq ↦ by
      have := congrArg (Order.chainProdRank d) heq; omega
    have hle : γ[i] ≤ γ[i + 1] := by
      rcases hC.isChain hmem_i hmem_s hne_step with hle | hge
      · exact hle
      · have := hC.lt_of_lt hmem_s hmem_i (lt_of_le_of_ne hge hne_step.symm)
        omega
    refine ⟨hle, ?_⟩
    have habs : (∑ j : Fin n, |((γ[i + 1] j).val : ℤ) - ((γ[i] j).val : ℤ)|) =
        (∑ j : Fin n, |((γ[i] j).val : ℤ) - ((γ[i + 1] j).val : ℤ)|) :=
      Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
    rw [habs, sum_abs_sub_eq_of_le hle, hrk_s, hrk_i]
    omega
  refine ⟨hlen, hnodup, hfin, hunit, fun hne' ↦ ?_⟩
  have hhead : γ.head hne' = γ[0]'(by omega) := List.head_eq_getElem hne'
  have hlast : γ.getLast hne' = γ[γ.length - 1]'(by omega) := List.getLast_eq_getElem hne'
  rw [hhead, hlast, (hget 0 (by omega)).2, (hget (γ.length - 1) (by omega)).2]
  omega

/-- **Katona's Bounded-Length Symmetric Chain Decomposition for Cuboids**: for every `1 ≤ l`
and `d : Fin n → ℕ`, there exist a symmetry sum `s : ℕ` (allowing odd `s`, corresponding to
half-integer symmetry level $s / 2$) and a finite family `Γ` of duplicate-free
unit-$\ell_1$-step tuple chains partitioning `(i : Fin n) → Fin (d i + 1)` such that each
chain in `Γ` either has length `l` or has length strictly less than `l` with first-plus-last
coordinate sum `s`. -/
theorem katona_lemma {n l : ℕ} (hl : 1 ≤ l) (d : Fin n → ℕ) :
    ∃ s : ℕ, ∃ Γ : Finset (List ((i : Fin n) → Fin (d i + 1))),
      (∀ γ ∈ Γ, γ.Nodup ∧ IsCuboidUnitStepChain d γ ∧
        (γ.length = l ∨
          ∃ hne : γ ≠ [], γ.length < l ∧
            Order.chainProdRank d (γ.head hne) + Order.chainProdRank d (γ.getLast hne) = s)) ∧
      ∀ x : (i : Fin n) → Fin (d i + 1), ∃! γ, γ ∈ Γ ∧ x ∈ γ := by
  classical
  obtain ⟨s, 𝒞, h𝒞⟩ := Order.exists_isBoundedSymmetricChainDecomp_chainProd d hl
  let toChain : {C : Finset ((i : Fin n) → Fin (d i + 1)) // C ∈ 𝒞} →
      List ((i : Fin n) → Fin (d i + 1)) := fun C ↦
    listOfSaturatedCuboidChain d C.1 (h𝒞.isBoundedSymmetricChain C.2).isSaturatedChain
      ((h𝒞.isBoundedSymmetricChain C.2).nonempty hl)
  have hspec : ∀ C : {C // C ∈ 𝒞},
      (toChain C).length = #C.1 ∧ (toChain C).Nodup ∧ (toChain C).toFinset = C.1 ∧
        IsCuboidUnitStepChain d (toChain C) ∧
        ∀ hne' : toChain C ≠ [],
          Order.chainProdRank d ((toChain C).head hne') +
            Order.chainProdRank d ((toChain C).getLast hne') =
            2 * Order.chainMinRank (Order.chainProdRank d) C.1 + #C.1 - 1 :=
    fun C ↦ listOfSaturatedCuboidChain_spec d C.1
      (h𝒞.isBoundedSymmetricChain C.2).isSaturatedChain
      ((h𝒞.isBoundedSymmetricChain C.2).nonempty hl)
  have hinj : Function.Injective toChain := fun C₁ C₂ heq ↦
    Subtype.ext (((hspec C₁).2.2.1).symm.trans ((congrArg List.toFinset heq).trans
      (hspec C₂).2.2.1))
  let Γ := 𝒞.attach.map ⟨toChain, hinj⟩
  refine ⟨s, Γ, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨C, _, rfl⟩ := Finset.mem_map.mp hγ
    obtain ⟨hlen, hnodup, _, hunit, hsum_eq⟩ := hspec C
    refine ⟨hnodup, hunit, ?_⟩
    rcases (Order.isBoundedSymmetricChain_iff.mp (h𝒞.isBoundedSymmetricChain C.2)).2 with
        hcard_l | ⟨_, hlt, hsum⟩
    · exact Or.inl (hlen.trans hcard_l)
    · exact Or.inr ⟨hunit.1, hlen.trans_lt hlt, (hsum_eq hunit.1).trans hsum⟩
  · intro x
    obtain ⟨C, ⟨hC, hxC⟩, huniq⟩ := h𝒞.existsUnique_mem x
    refine ⟨toChain ⟨C, hC⟩, ⟨Finset.mem_map.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩, ?_⟩
    · exact List.mem_toFinset.mp ((hspec ⟨C, hC⟩).2.2.1.symm ▸ hxC)
    · rintro γ ⟨hγ, hxγ⟩
      obtain ⟨D, _, rfl⟩ := Finset.mem_map.mp hγ
      have hxD : x ∈ D.1 := (hspec D).2.2.1 ▸ List.mem_toFinset.mpr hxγ
      have hDEq : D.1 = C := huniq D.1 ⟨D.2, hxD⟩
      exact congrArg toChain (Subtype.ext hDEq)

/-- Counterexample on the $1$-dimensional Boolean cuboid `Fin 1 → Fin 2` with length bound
`l = 3` showing that the symmetry sum cannot be restricted to even integers `2 * m`: no family
`Γ` of unit-$\ell_1$-step chains of length `3` or shorter than `3` with even first-plus-last
coordinate sum `2 * m` can even cover `Fin 1 → Fin 2` (whereas odd sum `s = 1` succeeds). -/
theorem counterexample_katona_lemma_even_sum :
    ∀ m : ℕ, ¬ ∃ Γ : Finset (List (Fin 1 → Fin 2)),
      (∀ γ ∈ Γ, IsCuboidUnitStepChain (fun _ : Fin 1 ↦ 1) γ ∧
        (γ.length = 3 ∨
          ∃ hne : γ ≠ [], γ.length < 3 ∧
            Order.chainProdRank (fun _ : Fin 1 ↦ 1) (γ.head hne) +
              Order.chainProdRank (fun _ : Fin 1 ↦ 1) (γ.getLast hne) = 2 * m)) ∧
      ∀ x : Fin 1 → Fin 2, ∃ γ ∈ Γ, x ∈ γ := by
  rintro m ⟨Γ, hchains, hcov⟩
  let z₀ : Fin 1 → Fin 2 := fun _ ↦ 0
  let z₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have hrk_le : ∀ x : Fin 1 → Fin 2, Order.chainProdRank (fun _ : Fin 1 ↦ 1) x ≤ 1 := fun x ↦
    (Order.chainProdRank_le_sum (fun _ : Fin 1 ↦ 1) x).trans_eq (by decide)
  have hlen_le_two : ∀ γ ∈ Γ, 1 ≤ γ.length ∧ γ.length ≤ 2 ∧
      ∀ hne : γ ≠ [],
        Order.chainProdRank (fun _ : Fin 1 ↦ 1) (γ.head hne) +
            Order.chainProdRank (fun _ : Fin 1 ↦ 1) (γ.getLast hne) =
          2 * Order.chainProdRank (fun _ : Fin 1 ↦ 1)
            (γ[0]'(List.length_pos_of_ne_nil hne)) + (γ.length - 1) := by
    intro γ hγ
    obtain ⟨hunit, _⟩ := hchains γ hγ
    have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hunit.1
    have hlast_rk := chainProdRank_getElem_of_isCuboidUnitStepChain hunit
      (γ.length - 1) (by omega)
    have hbound := hrk_le (γ[γ.length - 1]'(by omega))
    refine ⟨hpos, by omega, fun hne ↦ ?_⟩
    rw [List.head_eq_getElem hne, List.getLast_eq_getElem hne, hlast_rk]
    omega
  obtain ⟨γ₀, hγ₀, hz₀⟩ := hcov z₀
  obtain ⟨γ₁, hγ₁, hz₁⟩ := hcov z₁
  obtain ⟨hp₀, hl₀, hsum₀⟩ := hlen_le_two γ₀ hγ₀
  obtain ⟨hp₁, hl₁, hsum₁⟩ := hlen_le_two γ₁ hγ₁
  obtain ⟨k₀, hk₀, hget₀⟩ := List.mem_iff_getElem.mp hz₀
  obtain ⟨k₁, hk₁, hget₁⟩ := List.mem_iff_getElem.mp hz₁
  have hrk_z₀ : Order.chainProdRank (fun _ : Fin 1 ↦ 1) z₀ = 0 := by decide
  have hrk_z₁ : Order.chainProdRank (fun _ : Fin 1 ↦ 1) z₁ = 1 := by decide
  have hstep₀ := chainProdRank_getElem_of_isCuboidUnitStepChain (hchains γ₀ hγ₀).1 k₀ hk₀
  have hstep₁ := chainProdRank_getElem_of_isCuboidUnitStepChain (hchains γ₁ hγ₁).1 k₁ hk₁
  rw [hget₀, hrk_z₀] at hstep₀
  rw [hget₁, hrk_z₁] at hstep₁
  rcases (hchains γ₀ hγ₀).2 with h3₀ | ⟨hne₀, _, hev₀⟩
  · omega
  · rcases (hchains γ₁ hγ₁).2 with h3₁ | ⟨hne₁, _, hev₁⟩
    · omega
    · rw [hsum₀ hne₀] at hev₀
      rw [hsum₁ hne₁] at hev₁
      omega

/-- Every modular coordinate-sum layer `Order.modRankLayer (Order.chainProdRank d) (k + 1) p`
satisfies `IsCuboidBoundedL1Antichain d k`. -/
theorem isCuboidBoundedL1Antichain_modRankLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (k p : ℕ) :
    IsCuboidBoundedL1Antichain d k (Order.modRankLayer (Order.chainProdRank d) (k + 1) p) := by
  rw [isCuboidBoundedL1Antichain_iff_le_sub_chainProdRank]
  exact fun _ hx _ hy hne hxy ↦ Order.le_sub_rank_of_mem_modRankLayer
    (fun _ _ h ↦ Order.chainProdRank_strictMono d h) (k + 1) p hx hy hne hxy

/-- **Exact Maximum Size for Bounded-$\ell_1$-Difference Cuboid Antichains**: on any finite
cuboid `(i : ι) → Fin (d i + 1)`, there exists a residue `p < k + 1` whose modular rank layer
`Order.modRankLayer (Order.chainProdRank d) (k + 1) p` satisfies
`IsCuboidBoundedL1Antichain d k` and achieves the maximum possible cardinality among all
subsets satisfying `IsCuboidBoundedL1Antichain d k`. -/
theorem exists_modRankLayer_optimal_cuboidBoundedL1Antichain {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → ℕ) (k : ℕ) :
    ∃ p < k + 1,
      IsCuboidBoundedL1Antichain d k (Order.modRankLayer (Order.chainProdRank d) (k + 1) p) ∧
      ∀ A : Finset ((i : ι) → Fin (d i + 1)), IsCuboidBoundedL1Antichain d k A →
        #A ≤ #(Order.modRankLayer (Order.chainProdRank d) (k + 1) p) := by
  obtain ⟨s, 𝒞, h𝒞⟩ := Order.exists_isBoundedSymmetricChainDecomp_chainProd d (Nat.succ_pos k)
  let p := (s / 2) % (k + 1)
  have heq : Order.modRankLayer (Order.chainProdRank d) (k + 1) p =
      Order.modRankLayer (Order.chainProdRank d) (k + 1) (s / 2) := by
    ext x; simp [p]
  refine ⟨p, Nat.mod_lt _ (Nat.succ_pos k), isCuboidBoundedL1Antichain_modRankLayer d k p,
    fun A hA ↦ ?_⟩
  rw [heq]
  exact h𝒞.card_le_of_le_sub_rank (Nat.succ_pos k)
    (isCuboidBoundedL1Antichain_iff_le_sub_chainProdRank.mp hA)

/-- The maximum cardinality of a subset `A` of `(i : ι) → Fin (d i + 1)` satisfying
`IsCuboidBoundedL1Antichain d k A` equals
`(Finset.range (k + 1)).sup fun p ↦ #(Order.modRankLayer (Order.chainProdRank d) (k + 1) p)`. -/
theorem card_le_sup_modRankLayer_of_isCuboidBoundedL1Antichain {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → ℕ) (k : ℕ) :
    (∀ A : Finset ((i : ι) → Fin (d i + 1)), IsCuboidBoundedL1Antichain d k A →
        #A ≤ (Finset.range (k + 1)).sup
          fun p ↦ #(Order.modRankLayer (Order.chainProdRank d) (k + 1) p)) ∧
      ∃ A : Finset ((i : ι) → Fin (d i + 1)),
        IsCuboidBoundedL1Antichain d k A ∧
          #A = (Finset.range (k + 1)).sup
            fun p ↦ #(Order.modRankLayer (Order.chainProdRank d) (k + 1) p) := by
  obtain ⟨p, hp, hbw, hmax⟩ := exists_modRankLayer_optimal_cuboidBoundedL1Antichain d k
  have hsup_eq : #(Order.modRankLayer (Order.chainProdRank d) (k + 1) p) =
      (Finset.range (k + 1)).sup
        fun q ↦ #(Order.modRankLayer (Order.chainProdRank d) (k + 1) q) :=
    le_antisymm
      (Finset.le_sup (f := fun q ↦ #(Order.modRankLayer (Order.chainProdRank d) (k + 1) q))
        (Finset.mem_range.mpr hp))
      (Finset.sup_le fun q _ ↦ hmax _ (isCuboidBoundedL1Antichain_modRankLayer d k q))
  exact ⟨fun A hA ↦ hsup_eq ▸ hmax A hA,
    ⟨Order.modRankLayer (Order.chainProdRank d) (k + 1) p, hbw, hsup_eq⟩⟩

/-- On $\{0, \dots, d\}^n$, every modular coordinate-sum layer `modSumLayer d n (k + 1) p`
satisfies `IsCuboidBoundedL1Antichain (fun _ ↦ d) k`. -/
theorem isCuboidBoundedL1Antichain_modSumLayer (d n k p : ℕ) :
    IsCuboidBoundedL1Antichain (fun _ : Fin n ↦ d) k (modSumLayer d n (k + 1) p) := by
  rw [modSumLayer_eq_modRankLayer]
  exact isCuboidBoundedL1Antichain_modRankLayer (fun _ : Fin n ↦ d) k p

/-- On $\{0, \dots, d\}^n$, the maximum cardinality of a subset `A` satisfying
`IsCuboidBoundedL1Antichain (fun _ ↦ d) k A` equals
`(Finset.range (k + 1)).sup fun p ↦ #(modSumLayer d n (k + 1) p)`. -/
theorem card_le_sup_modSumLayer_of_isCuboidBoundedL1Antichain (d n k : ℕ) :
    (∀ A : Finset (Fin n → Fin (d + 1)), IsCuboidBoundedL1Antichain (fun _ : Fin n ↦ d) k A →
        #A ≤ (Finset.range (k + 1)).sup fun p ↦ #(modSumLayer d n (k + 1) p)) ∧
      ∃ p ∈ Finset.range (k + 1),
        IsCuboidBoundedL1Antichain (fun _ : Fin n ↦ d) k (modSumLayer d n (k + 1) p) ∧
          #(modSumLayer d n (k + 1) p) =
            (Finset.range (k + 1)).sup fun q ↦ #(modSumLayer d n (k + 1) q) := by
  obtain ⟨p, hp, hbw, hmax⟩ :=
    exists_modRankLayer_optimal_cuboidBoundedL1Antichain (fun _ : Fin n ↦ d) k
  have hsup_eq : #(modSumLayer d n (k + 1) p) =
      (Finset.range (k + 1)).sup fun q ↦ #(modSumLayer d n (k + 1) q) :=
    le_antisymm
      (Finset.le_sup (f := fun q ↦ #(modSumLayer d n (k + 1) q)) (Finset.mem_range.mpr hp))
      (Finset.sup_le fun q _ ↦ by
        rw [modSumLayer_eq_modRankLayer, modSumLayer_eq_modRankLayer]
        exact hmax _ (isCuboidBoundedL1Antichain_modRankLayer (fun _ : Fin n ↦ d) k q))
  refine ⟨fun A hA ↦ ?_, ⟨p, Finset.mem_range.mpr hp, ?_, hsup_eq⟩⟩
  · rw [← hsup_eq, modSumLayer_eq_modRankLayer]
    exact hmax A hA
  · rwa [modSumLayer_eq_modRankLayer]

/-- Concrete counterexample at $d = 5, n = 1, k = 3$ showing that for $d \ge 2$ the middle
residue $\lfloor d n / 2 \rfloor \bmod (k + 1)$ (and $\lceil d n / 2 \rceil \bmod (k + 1)$)
need not maximize `#(modSumLayer d n (k + 1) p)`: both middle residues `2` and `3` have layer
size `1` in $\{0, 1, 2, 3, 4, 5\}^1$, whereas residue `0` gives the valid bounded-$\ell_1$
antichain `{0, 4}` of size `2`. -/
theorem counterexample_another_problem_middle_residue :
    IsCuboidBoundedL1Antichain (fun _ : Fin 1 ↦ 5) 3 (modSumLayer 5 1 4 0) ∧
      #(modSumLayer 5 1 4 (5 * 1 / 2)) = 1 ∧
      #(modSumLayer 5 1 4 ((5 * 1 + 1) / 2)) = 1 ∧
      #(modSumLayer 5 1 4 0) = 2 ∧
      #(modSumLayer 5 1 4 (5 * 1 / 2)) < #(modSumLayer 5 1 4 0) := by
  have hc2 : #(modSumLayer 5 1 4 (5 * 1 / 2)) = 1 := by
    rw [modSumLayer_def, coordSum_def]; decide
  have hc3 : #(modSumLayer 5 1 4 ((5 * 1 + 1) / 2)) = 1 := by
    rw [modSumLayer_def, coordSum_def]; decide
  have hc0 : #(modSumLayer 5 1 4 0) = 2 := by
    rw [modSumLayer_def, coordSum_def]; decide
  exact ⟨isCuboidBoundedL1Antichain_modSumLayer 5 1 3 0, hc2, hc3, hc0, by omega⟩

/-! ### Modular binomial sum comparison and midpoint-distance ordering -/

/-- **Modular Binomial Layer Comparison (`2 ≤ k`)**: for `2 ≤ k`, any `n : ℕ`, and any integer
residues `m, m' : ℤ`, the modular binomial sum `Nat.modChooseSum (k + 1) n m` is strictly larger
than `Nat.modChooseSum (k + 1) n m'` if and only if the closest element of
`Nat.modChooseIndices (k + 1) n m` to $n / 2$ is strictly closer than that of
`Nat.modChooseIndices (k + 1) n m'`. -/
theorem layers_modulo_largest {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m m' : ℤ) :
    Nat.modChooseSum (k + 1) n m' < Nat.modChooseSum (k + 1) n m ↔
      Nat.modChooseDist (k + 1) n m < Nat.modChooseDist (k + 1) n m' :=
  Nat.modChooseSum_lt_modChooseSum_iff (by omega) n m m'

/-- Weak-inequality companion to `layers_modulo_largest` for `2 ≤ k`. -/
theorem layers_modulo_largest_le_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m m' : ℤ) :
    Nat.modChooseSum (k + 1) n m' ≤ Nat.modChooseSum (k + 1) n m ↔
      Nat.modChooseDist (k + 1) n m ≤ Nat.modChooseDist (k + 1) n m' :=
  Nat.modChooseSum_le_modChooseSum_iff (by omega) n m m'

/-- Equality companion to `layers_modulo_largest` for `2 ≤ k`. -/
theorem layers_modulo_largest_eq_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m m' : ℤ) :
    Nat.modChooseSum (k + 1) n m = Nat.modChooseSum (k + 1) n m' ↔
      Nat.modChooseDist (k + 1) n m = Nat.modChooseDist (k + 1) n m' :=
  Nat.modChooseSum_eq_modChooseSum_iff (by omega) n m m'

/-- For `2 ≤ k`, a residue `m : ℤ` attains the maximum modular binomial sum
`Nat.modChooseSum (k + 1) n (n / 2 : ℕ)` if and only if `m` is congruent modulo `k + 1` to
`n / 2` or `(n + 1) / 2`. -/
theorem layers_modulo_largest_eq_middle_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) :
    Nat.modChooseSum (k + 1) n m = Nat.modChooseSum (k + 1) n (n / 2 : ℕ) ↔
      (m ≡ ((n / 2 : ℕ) : ℤ) [ZMOD ((k + 1 : ℕ) : ℤ)] ∨
        m ≡ (((n + 1) / 2 : ℕ) : ℤ) [ZMOD ((k + 1 : ℕ) : ℤ)]) := by
  refine ⟨fun heq ↦ ?_, fun hmod ↦ ?_⟩
  · have hdist : Nat.modChooseDist (k + 1) n m = ((n % 2 : ℕ) : WithTop ℕ) :=
      ((layers_modulo_largest_eq_iff hk n m (n / 2 : ℕ)).mp heq).trans
        (Nat.modChooseDist_half (k + 1) n)
    have hne : (Nat.modChooseIndices (k + 1) n m).Nonempty := by
      rw [← Nat.modChooseDist_lt_top_iff, hdist]
      exact WithTop.natCast_lt_top _
    rw [Nat.modChooseDist_def] at hdist
    obtain ⟨i, hi, hinf⟩ := Finset.exists_mem_eq_inf (Nat.modChooseIndices (k + 1) n m) hne
      (fun j ↦ (((2 * (j : ℤ) - (n : ℤ)).natAbs : ℕ) : WithTop ℕ))
    have habs : (2 * (i : ℤ) - (n : ℤ)).natAbs = n % 2 :=
      WithTop.coe_eq_coe.mp (hdist.symm.trans hinf).symm
    have hi_mod := (Nat.mem_modChooseIndices.mp hi).2
    rcases (by omega : i = n / 2 ∨ i = (n + 1) / 2) with rfl | rfl
    · exact Or.inl hi_mod.symm
    · exact Or.inr hi_mod.symm
  · rcases hmod with h1 | h2
    · exact Nat.modChooseSum_congr h1
    · exact (Nat.modChooseSum_congr h2).trans
        (Nat.modChooseSum_half_eq_succ_half (k + 1) n).symm

/-- Concrete counterexample at $k = 2, n = 3, m = 1, m' = 3$ showing that defining the index
set $L(n, m)$ modulo `k` instead of `k + 1` falsifies the midpoint-distance equivalence:
`Nat.modChooseIndices 2 3 1 = Nat.modChooseIndices 2 3 3 = {1, 3}` have equal midpoint
distance `Nat.modChooseDist 2 3 1 = Nat.modChooseDist 2 3 3`, whereas
`Nat.modChooseSum 3 3 3 = 2 < 3 = Nat.modChooseSum 3 3 1`. -/
theorem counterexample_layers_modulo_mod_k :
    Nat.modChooseIndices 2 3 1 = {1, 3} ∧
      Nat.modChooseIndices 2 3 3 = {1, 3} ∧
      Nat.modChooseDist 2 3 1 = Nat.modChooseDist 2 3 3 ∧
      Nat.modChooseSum 3 3 3 = 2 ∧
      Nat.modChooseSum 3 3 1 = 3 ∧
      ¬ (Nat.modChooseSum (2 + 1) 3 3 < Nat.modChooseSum (2 + 1) 3 1 ↔
          Nat.modChooseDist 2 3 1 < Nat.modChooseDist 2 3 3) := by
  have hind₁ : Nat.modChooseIndices 2 3 1 = {1, 3} := by
    ext i
    simp only [Nat.mem_modChooseIndices, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hle, hm⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [Int.modEq_iff_dvd] at hm; omega
    · rcases h with rfl | rfl <;> exact ⟨by omega, by decide⟩
  have hind₂ : Nat.modChooseIndices 2 3 3 = {1, 3} := by
    ext i
    simp only [Nat.mem_modChooseIndices, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hle, hm⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [Int.modEq_iff_dvd] at hm; omega
    · rcases h with rfl | rfl <;> exact ⟨by omega, by decide⟩
  have hdist : Nat.modChooseDist 2 3 1 = Nat.modChooseDist 2 3 3 := by
    rw [Nat.modChooseDist_def, Nat.modChooseDist_def, hind₁, hind₂]
  have hsum₃ : Nat.modChooseSum 3 3 3 = 2 := by
    rw [Nat.modChooseSum_eq_sum_ite]; decide
  have hsum₁ : Nat.modChooseSum 3 3 1 = 3 := by
    rw [Nat.modChooseSum_eq_sum_ite]; decide
  refine ⟨hind₁, hind₂, hdist, hsum₃, hsum₁, ?_⟩
  rw [show 2 + 1 = 3 from rfl, hsum₃, hsum₁, hdist]
  simp

end Papers.arxiv_2509_26493
