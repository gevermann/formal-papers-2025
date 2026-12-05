module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Fang, Ava Irons, Ella Lippelman,
   Steven J. Miller, "Benford Behavior in Stick Fragmentation Problems", arXiv:2508.17360,
   https://arxiv.org/abs/2508.17360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17360.Defs

import Mathlib.Data.Sym.Card

/-!
# Multinomial Reduction and Telescoping Factorization for Stick Fragmentation

Combinatorial, multinomial, and logarithmic ratio factorization properties for the fixed
multi-proportion 1-dimensional stick fragmentation model of `arXiv:2508.17360` (*Benford Behavior in
Stick Fragmentation Problems*, Fang–Irons–Lippelman–Miller), built on
`Papers.arxiv_2508_17360.Defs` and canonical `TauCeti.Probability.uniformSimplex` /
`TauCeti.Probability.multinomialMeasure_real_singleton` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17360.cutCounts_mem_piAntidiag`,
  `Papers.arxiv_2508_17360.cutProportion_two`: antidiagonal membership of cut counts and the
  two-piece ($m = 2$) specialization.
* `Papers.arxiv_2508_17360.stageMeasure_real_singleton`,
  `Papers.arxiv_2508_17360.stageMeasure_real_set`: uniform path probabilities on `Fin N → Fin m`.
* `Papers.arxiv_2508_17360.pathStickLength_eq_multinomialStickLength`,
  `Papers.arxiv_2508_17360.card_piAntidiag_fin`: reduction of path stick lengths to cut counts
  and the $\binom{m + N - 1}{N}$ count of distinct $N$-stage exponent tuples.
* `Papers.arxiv_2508_17360.map_cutCounts_stageMeasure`,
  `Papers.arxiv_2508_17360.card_filter_cutCounts_eq_multinomial`,
  `Papers.arxiv_2508_17360.multinomial_eq_factorial_div_prod`,
  `Papers.arxiv_2508_17360.multinomialMeasure_real_singleton_eq`,
  `Papers.arxiv_2508_17360.multinomialTheorem_factorial`: multinomial law of cut counts, fiber
  cardinalities, real factorial multinomial coefficients, and the Multinomial Theorem.
* `Papers.arxiv_2508_17360.fragMeasure_real_preimage_fragStickLength`,
  `Papers.arxiv_2508_17360.fragMeasure_real_preimage_eq_div`,
  `Papers.arxiv_2508_17360.fragMeasure_real_preimage_eq_multinomialMeasure`,
  `Papers.arxiv_2508_17360.fragMeasure_real_preimage_eq_sum_multinomial`: exact probability
  bridges between the infinite product trajectory space, uniform path counting, and multinomial
  weights.
* `Papers.arxiv_2508_17360.multinomialStickLength_telescoping`,
  `Papers.arxiv_2508_17360.logb_pathStickLength`,
  `Papers.arxiv_2508_17360.logb_pathStickLength_telescoping`: telescoping adjacent-ratio
  factorization and its base-$b$ logarithmic form.
-/

public section

namespace Papers.arxiv_2508_17360

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

/-! ### Cut count antidiagonal membership, two-piece specialization, and stage probabilities -/

/-- Every cut count vector `cutCounts σ` belongs to `Finset.piAntidiag Finset.univ N`. -/
theorem cutCounts_mem_piAntidiag {m N : ℕ} (σ : Fin N → Fin m) :
    cutCounts σ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) N := by
  rw [Finset.mem_piAntidiag]
  exact ⟨sum_cutCounts σ, fun _ _ ↦ Finset.mem_univ _⟩

/-- For $m = 2$ and single cut proportion $p$, `cutProportion (fun _ ↦ p)` is `![p, 1 - p]`. -/
theorem cutProportion_two (p : ℝ) : cutProportion (m := 2) (fun _ ↦ p) = ![p, 1 - p] := by
  ext j
  fin_cases j <;> simp [cutProportion_def]

/-- Every stage-$N$ path $\sigma : \mathrm{Fin}\, N \to \mathrm{Fin}\, m$ has probability $m^{-N}$
under `stageMeasure m N`. -/
@[simp]
theorem stageMeasure_real_singleton (m N : ℕ) [NeZero m] (σ : Fin N → Fin m) :
    (stageMeasure m N).real {σ} = (m : ℝ)⁻¹ ^ N := by
  rw [stageMeasure_def, measureReal_def]
  have hpi : ({σ} : Set (Fin N → Fin m)) = Set.univ.pi fun t ↦ {σ t} := by
    ext τ; simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  simp only [categoricalMeasure_singleton, uniformSimplex_weights_apply, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  rw [ENNReal.toReal_pow]
  simp

/-- Exact counting formula for subsets under `stageMeasure m N`: the probability of any set $s$
is `s.ncard / m^N`. -/
theorem stageMeasure_real_set (m N : ℕ) [NeZero m] (s : Set (Fin N → Fin m)) :
    (stageMeasure m N).real s = (s.ncard : ℝ) / (m ^ N : ℝ) := by
  classical
  have hset : s = ↑(Finset.univ.filter fun σ : Fin N → Fin m ↦ σ ∈ s) := by
    ext σ; simp
  have hcard : s.ncard = (Finset.univ.filter fun σ : Fin N → Fin m ↦ σ ∈ s).card := by
    conv_lhs => rw [hset]
    exact Set.ncard_coe_finset _
  conv_lhs => rw [hset]
  rw [← sum_measureReal_singleton, hcard]
  simp only [stageMeasure_real_singleton, Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

/-! ### Stick length reduction, combinatorics, and multinomial coefficients -/

/-- Any path stick length depends on $\sigma$ solely through its cut count vector `cutCounts σ`. -/
theorem pathStickLength_eq_multinomialStickLength {m N : ℕ} (L : ℝ) (w : Fin m → ℝ)
    (σ : Fin N → Fin m) :
    pathStickLength L w σ = multinomialStickLength L w (cutCounts σ) := by
  rw [pathStickLength_def, multinomialStickLength_def]
  congr 1
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin N)) σ (fun t ↦ w (σ t))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  calc ∏ t ∈ Finset.univ.filter (fun t ↦ σ t = j), w (σ t)
      = ∏ _t ∈ Finset.univ.filter (fun t ↦ σ t = j), w j :=
          Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    _ = w j ^ cutCounts σ j := by rw [Finset.prod_const, cutCounts_def]

/-- Exact count of distinct $N$-stage exponent tuples in `Finset.piAntidiag Finset.univ N`:
$\binom{m + N - 1}{N}$ (unordered sampling with replacement). -/
theorem card_piAntidiag_fin (m N : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin m)) N).card = Nat.choose (m + N - 1) N := by
  rw [← Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin m)) N, Finset.card_map,
    Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- The cut count vector under `stageMeasure m N` follows
`multinomialMeasure N (uniformSimplex (Fin m))`. -/
theorem map_cutCounts_stageMeasure (m N : ℕ) [NeZero m] :
    (stageMeasure m N).map cutCounts = multinomialMeasure N (uniformSimplex (Fin m)) := by
  have hcc : cutCounts (m := m) (N := N) = fun x i ↦ (Finset.univ.filter fun j ↦ x j = i).card :=
    rfl
  rw [stageMeasure_def, hcc]
  simpa only [Fintype.card_fin] using
    map_card_filter_pi_categoricalMeasure (J := Fin N) (uniformSimplex (Fin m))

/-- Real factorial formula for the multinomial coefficient:
`Nat.multinomial s k = (∑ i ∈ s, k i)! / ∏ i ∈ s, (k i)!`. -/
theorem multinomial_eq_factorial_div_prod {α : Type*} (s : Finset α) (k : α → ℕ) :
    (Nat.multinomial s k : ℝ) =
      ((∑ i ∈ s, k i).factorial : ℝ) / ∏ i ∈ s, ((k i).factorial : ℝ) := by
  have hprod : (∏ i ∈ s, ((k i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))
  apply (eq_div_iff hprod).2
  rw [mul_comm]
  exact_mod_cast Nat.multinomial_spec s k

/-- Multinomial singleton probability formula for general $p \in \Delta_{m-1}$ and
$\sum_{j=1}^m k_j = N$:
$\mathbb{P}((X) = (k)) = \binom{N}{k_1, \dots, k_m} \prod_{j=1}^m p_j^{k_j}$. -/
theorem multinomialMeasure_real_singleton_eq (m N : ℕ) (p : StdSimplex NNReal (Fin m))
    (k : Fin m → ℕ) (hk : ∑ j, k j = N) :
    (multinomialMeasure N p).real {k} =
      (Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin m, (p.weights j : ℝ) ^ k j := by
  rw [multinomialMeasure_real_singleton N p k, ite_eq_left hk,
    multinomial_eq_factorial_div_prod, hk]

/-- Exact combinatorial identity: the number of paths
$\sigma : \mathrm{Fin}\, N \to \mathrm{Fin}\, m$ with cut counts $k$ ($\sum_j k_j = N$) equals
`Nat.multinomial Finset.univ k`. -/
theorem card_filter_cutCounts_eq_multinomial (m N : ℕ) (k : Fin m → ℕ) (hk : ∑ j, k j = N) :
    (Finset.univ.filter fun σ : Fin N → Fin m ↦ cutCounts σ = k).card =
      Nat.multinomial Finset.univ k := by
  by_cases hm : m = 0
  · subst hm
    have hN : N = 0 := by simpa using hk.symm
    subst hN
    have huniq : k = Fin.elim0 := funext fun j ↦ j.elim0
    subst huniq
    have hfilt : (Finset.univ.filter fun σ : Fin 0 → Fin 0 ↦ cutCounts σ = Fin.elim0) =
        Finset.univ := Finset.filter_eq_self.mpr fun _ _ ↦ funext fun j ↦ j.elim0
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp [Nat.multinomial]
  · have : NeZero m := ⟨hm⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmap : ((stageMeasure m N).map cutCounts).real {k} =
        (multinomialMeasure N (uniformSimplex (Fin m))).real {k} := by
      rw [map_cutCounts_stageMeasure m N]
    rw [map_measureReal_apply (measurable_of_finite cutCounts) (measurableSet_singleton k)] at hmap
    have hpre : cutCounts ⁻¹' {k} = {σ : Fin N → Fin m | cutCounts σ = k} := rfl
    have hfilt_eq : ({σ : Fin N → Fin m | cutCounts σ = k} : Set (Fin N → Fin m)) =
        ↑(Finset.univ.filter fun σ : Fin N → Fin m ↦ cutCounts σ = k) := by
      ext σ; simp
    rw [hpre, stageMeasure_real_set, hfilt_eq, Set.ncard_coe_finset] at hmap
    have hmult : (multinomialMeasure N (uniformSimplex (Fin m))).real {k} =
        (Nat.multinomial Finset.univ k : ℝ) / (m ^ N : ℝ) := by
      rw [multinomialMeasure_real_singleton_eq m N (uniformSimplex (Fin m)) k hk]
      simp only [uniformSimplex_weights_apply, Fintype.card_fin, NNReal.coe_inv, NNReal.coe_natCast]
      rw [Finset.prod_pow_eq_pow_sum, hk, inv_pow, div_eq_mul_inv]
    rw [hmult] at hmap
    have hden : (m ^ N : ℝ) ≠ 0 := pow_ne_zero N hm_pos.ne'
    have hcard_real :
        ((Finset.univ.filter fun σ : Fin N → Fin m ↦ cutCounts σ = k).card : ℝ) =
          (Nat.multinomial Finset.univ k : ℝ) :=
      mul_right_cancel₀ (inv_ne_zero hden) (by simpa [div_eq_mul_inv] using hmap)
    exact_mod_cast hcard_real

/-- **Multinomial Theorem** in real factorial form:
$(\sum_{i=1}^m p_i)^N = \sum_{k_1+\cdots+k_m = N} \frac{N!}{k_1! \cdots k_m!}
\prod_{i=1}^m p_i^{k_i}$. -/
theorem multinomialTheorem_factorial (m N : ℕ) (p : Fin m → ℝ) :
    (∑ i : Fin m, p i) ^ N =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) N,
        ((N.factorial : ℝ) / ∏ i : Fin m, ((k i).factorial : ℝ)) * ∏ i : Fin m, p i ^ k i := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [multinomial_eq_factorial_div_prod, (Finset.mem_piAntidiag.mp hk).1]

/-! ### Exact probability bridges between infinite trajectories, finite paths, and multinomials -/

/-- The stage-$N$ probability of any event `Q (fragStickLength L w N ω)` under `fragMeasure m`
equals its probability under `stageMeasure m N` on `Fin N → Fin m`. -/
theorem fragMeasure_real_preimage_fragStickLength (m N : ℕ) [NeZero m] (L : ℝ) (w : Fin m → ℝ)
    (Q : ℝ → Prop) :
    (fragMeasure m).real {ω | Q (fragStickLength L w N ω)} =
      (stageMeasure m N).real {σ | Q (pathStickLength L w σ)} := by
  have hs : MeasurableSet {σ : Fin N → Fin m | Q (pathStickLength L w σ)} :=
    MeasurableSet.of_discrete
  rw [← map_prefixPath_fragMeasure m N,
    map_measureReal_apply (measurable_prefixPath N) hs]
  rfl

/-- Exact uniform path-counting formula: the probability of `{ω | Q (fragStickLength L w N ω)}`
under `fragMeasure m` equals `{σ : Fin N → Fin m | Q (pathStickLength L w σ)}.ncard / m^N`. -/
theorem fragMeasure_real_preimage_eq_div (m N : ℕ) [NeZero m] (L : ℝ) (w : Fin m → ℝ)
    (Q : ℝ → Prop) :
    (fragMeasure m).real {ω | Q (fragStickLength L w N ω)} =
      ({σ : Fin N → Fin m | Q (pathStickLength L w σ)}.ncard : ℝ) / (m ^ N : ℝ) := by
  rw [fragMeasure_real_preimage_fragStickLength, stageMeasure_real_set]

/-- Multinomial reduction formula: the probability of `{ω | Q (fragStickLength L w N ω)}` under
`fragMeasure m` equals
`(multinomialMeasure N (uniformSimplex (Fin m))).real {k | Q (multinomialStickLength L w k)}`. -/
theorem fragMeasure_real_preimage_eq_multinomialMeasure (m N : ℕ) [NeZero m] (L : ℝ)
    (w : Fin m → ℝ) (Q : ℝ → Prop) :
    (fragMeasure m).real {ω | Q (fragStickLength L w N ω)} =
      (multinomialMeasure N (uniformSimplex (Fin m))).real
        {k | Q (multinomialStickLength L w k)} := by
  have hs : MeasurableSet {k : Fin m → ℕ | Q (multinomialStickLength L w k)} :=
    MeasurableSet.of_discrete
  rw [fragMeasure_real_preimage_fragStickLength, ← map_cutCounts_stageMeasure m N,
    map_measureReal_apply (measurable_of_finite cutCounts) hs]
  congr 1
  ext σ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, pathStickLength_eq_multinomialStickLength]

/-- Multinomial coefficient sum formula: the probability of `{ω | Q (fragStickLength L w N ω)}`
under `fragMeasure m` equals the sum of multinomial coefficients over matching exponent tuples
divided by $m^N$. -/
theorem fragMeasure_real_preimage_eq_sum_multinomial (m N : ℕ) [NeZero m] (L : ℝ)
    (w : Fin m → ℝ) (Q : ℝ → Prop) [DecidablePred Q] :
    (fragMeasure m).real {ω | Q (fragStickLength L w N ω)} =
      (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin m)) N).filter
          (fun k ↦ Q (multinomialStickLength L w k)),
        (Nat.multinomial Finset.univ k : ℝ)) / (m ^ N : ℝ) := by
  rw [fragMeasure_real_preimage_eq_div]
  congr 1
  have hset : ({σ : Fin N → Fin m | Q (pathStickLength L w σ)} : Set (Fin N → Fin m)) =
      ↑(Finset.univ.filter fun σ : Fin N → Fin m ↦ Q (pathStickLength L w σ)) := by
    ext σ; simp
  rw [hset, Set.ncard_coe_finset]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun σ : Fin N → Fin m ↦ Q (pathStickLength L w σ))
    (t := (Finset.piAntidiag (Finset.univ : Finset (Fin m)) N).filter
      fun k ↦ Q (multinomialStickLength L w k))
    (f := cutCounts)
    (fun σ hσ ↦ Finset.mem_filter.mpr
      ⟨cutCounts_mem_piAntidiag σ,
        pathStickLength_eq_multinomialStickLength L w σ ▸ (Finset.mem_filter.mp hσ).2⟩)
  rw [hfib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfilt :
      (Finset.univ.filter fun σ : Fin N → Fin m ↦ Q (pathStickLength L w σ)).filter
        (fun σ ↦ cutCounts σ = k) =
      Finset.univ.filter fun σ : Fin N → Fin m ↦ cutCounts σ = k := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      pathStickLength_eq_multinomialStickLength]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hk).2, h⟩⟩
  rw [hfilt, card_filter_cutCounts_eq_multinomial m N k
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hk).1).1]

/-! ### Telescoping ratio factorization -/

private lemma prod_pow_telescoping :
    ∀ (n : ℕ) (w : Fin (n + 1) → ℝ), (∀ j, w j ≠ 0) → ∀ k : Fin (n + 1) → ℕ,
      ∏ j : Fin (n + 1), w j ^ k j =
        (∏ i : Fin n,
          (w (adjLeft i) / w (adjRight i)) ^
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ i.1), k j) *
          (w ⟨n, Nat.lt_succ_self n⟩) ^ (∑ j : Fin (n + 1), k j)
  | 0, w, _, k => by
    simp [Finset.univ_eq_empty]
  | n + 1, w, hw, k => by
    let w' : Fin (n + 1) → ℝ := Fin.init w
    let k' : Fin (n + 1) → ℕ := Fin.init k
    have hw' : ∀ j, w' j ≠ 0 := fun j ↦ hw j.castSucc
    have hih := prod_pow_telescoping n w' hw' k'
    have hsplit : ∏ j : Fin (n + 2), w j ^ k j =
        (∏ j : Fin (n + 1), w' j ^ k' j) * w (Fin.last (n + 1)) ^ k (Fin.last (n + 1)) := by
      simpa only [w', k', Fin.init_def] using
        Fin.prod_univ_castSucc (fun j : Fin (n + 2) ↦ w j ^ k j)
    have hsum : ∑ j : Fin (n + 2), k j =
        (∑ j : Fin (n + 1), k' j) + k (Fin.last (n + 1)) := by
      simpa only [k', Fin.init_def] using Fin.sum_univ_castSucc k
    have hprod_split :
        ∏ i : Fin (n + 1),
          (w (adjLeft i) / w (adjRight i)) ^
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ j.1 ≤ i.1), k j =
        (∏ i : Fin n,
          (w' (adjLeft i) / w' (adjRight i)) ^
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ i.1), k' j) *
          (w' ⟨n, Nat.lt_succ_self n⟩ / w (Fin.last (n + 1))) ^ (∑ j : Fin (n + 1), k' j) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hl : adjLeft (m := n + 2) i.castSucc = (adjLeft (m := n + 1) i).castSucc := rfl
        have hr : adjRight (m := n + 2) i.castSucc = (adjRight (m := n + 1) i).castSucc := by
          ext; simp [val_adjRight]
        have hsum_i :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ j.1 ≤ i.castSucc.1), k j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ i.1), k' j := by
          rw [Finset.sum_filter, Finset.sum_filter]
          conv_lhs => rw [Fin.sum_univ_castSucc]
          have hlast_not : ¬ (Fin.last (n + 1) : Fin (n + 2)).1 ≤ i.castSucc.1 := by
            simp only [Fin.val_last, Fin.val_castSucc]; omega
          rw [ite_eq_right hlast_not, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [k', Fin.init_def]
        rw [hl, hr, hsum_i]; rfl
      · have hl_last : adjLeft (m := n + 2) (Fin.last n) =
            (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc := by
          ext; simp
        have hr_last : adjRight (m := n + 2) (Fin.last n) = Fin.last (n + 1) := by
          ext; simp [val_adjRight]
        have hsum_last :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ j.1 ≤ (Fin.last n).1), k j =
              ∑ j : Fin (n + 1), k' j := by
          rw [Finset.sum_filter]
          conv_lhs => rw [Fin.sum_univ_castSucc]
          have hlast_not : ¬ (Fin.last (n + 1) : Fin (n + 2)).1 ≤ (Fin.last n).1 := by simp
          rw [ite_eq_right hlast_not, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : j.castSucc.1 ≤ (Fin.last n).1 := Nat.le_of_lt_succ j.2
          rw [ite_eq_left hj]; rfl
        rw [hl_last, hr_last, hsum_last]; rfl
    rw [hsplit, hih, hprod_split]
    have hlast_eq : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [hlast_eq, hsum, pow_add, div_pow]
    have hne : w (Fin.last (n + 1)) ≠ 0 := hw (Fin.last (n + 1))
    have hpow_ne : w (Fin.last (n + 1)) ^ (∑ j : Fin (n + 1), k' j) ≠ 0 := pow_ne_zero _ hne
    field_simp [hpow_ne]

/-- **Telescoping stick-length factorization**:
$L \prod_{j=1}^m w_j^{k_j} =
L \cdot \left(\prod_{i=1}^{m-1} (w_i / w_{i+1})^{\sum_{j=1}^i k_j}\right) \cdot
w_m^{\sum_{j=1}^m k_j}$. -/
theorem multinomialStickLength_telescoping {m : ℕ} (hm : 0 < m) (L : ℝ) {w : Fin m → ℝ}
    (hw : ∀ j, w j ≠ 0) (k : Fin m → ℕ) :
    multinomialStickLength L w k =
      L * (∏ i : Fin (m - 1),
        (w (adjLeft i) / w (adjRight i)) ^
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), k j) *
        (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ^ (∑ j : Fin m, k j) := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero 0 hm)
  | succ n =>
    rw [multinomialStickLength_def, prod_pow_telescoping n w hw k, mul_assoc]
    rfl

/-- Base-$b$ logarithm of `pathStickLength L w σ`:
$\log_b(L \prod_{t \in \mathrm{Fin}\, N} w_{\sigma(t)}) =
\log_b L + \sum_{t \in \mathrm{Fin}\, N} \log_b(w_{\sigma(t)})$. -/
theorem logb_pathStickLength {m : ℕ} {b L : ℝ} (hL : 0 < L) {w : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {N : ℕ} (σ : Fin N → Fin m) :
    Real.logb b (pathStickLength L w σ) =
      Real.logb b L + ∑ t : Fin N, Real.logb b (w (σ t)) := by
  have hprod_pos : 0 < ∏ t : Fin N, w (σ t) := Finset.prod_pos fun t _ ↦ hw (σ t)
  rw [pathStickLength_def, Real.logb_mul hL.ne' hprod_pos.ne']
  congr 1
  exact Real.logb_prod (Finset.univ : Finset (Fin N)) (fun t ↦ w (σ t))
    fun t _ ↦ (hw (σ t)).ne'

/-- Base-$b$ logarithmic form of the telescoping stick-length factorization for
`pathStickLength`. -/
theorem logb_pathStickLength_telescoping {m : ℕ} (hm : 0 < m) {b L : ℝ} (hL : 0 < L)
    {w : Fin m → ℝ} (hw : ∀ j, 0 < w j) {N : ℕ} (σ : Fin N → Fin m) :
    Real.logb b (pathStickLength L w σ) =
      (Real.logb b L + (N : ℝ) * Real.logb b (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) +
        ∑ i : Fin (m - 1),
          ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), cutCounts σ j : ℕ) : ℝ) *
            Real.logb b (w (adjLeft i) / w (adjRight i)) := by
  have hw_ne : ∀ j, w j ≠ 0 := fun j ↦ (hw j).ne'
  rw [pathStickLength_eq_multinomialStickLength, multinomialStickLength_telescoping hm L hw_ne]
  have hprod_pos : 0 <
      ∏ i : Fin (m - 1),
        (w (adjLeft i) / w (adjRight i)) ^
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), cutCounts σ j :=
    Finset.prod_pos fun i _ ↦ pow_pos (div_pos (hw _) (hw _)) _
  have hlast_pos : 0 < (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ^ (∑ j : Fin m, cutCounts σ j) :=
    pow_pos (hw _) _
  rw [Real.logb_mul (mul_pos hL hprod_pos).ne' hlast_pos.ne',
    Real.logb_mul hL.ne' hprod_pos.ne', Real.logb_pow, sum_cutCounts,
    Real.logb_prod (Finset.univ : Finset (Fin (m - 1)))
      (fun i ↦ (w (adjLeft i) / w (adjRight i)) ^
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), cutCounts σ j)
      (fun i _ ↦ (pow_pos (div_pos (hw _) (hw _)) _).ne')]
  simp_rw [Real.logb_pow]
  ring

end Papers.arxiv_2508_17360
