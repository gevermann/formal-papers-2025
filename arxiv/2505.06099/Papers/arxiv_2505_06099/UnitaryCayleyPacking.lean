module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Hamed-Labbafian, Mostafa Tavakoli,
   Mojgan Afkhami, Sandi Klavžar, "Packing chromatic number of unitary Cayley graphs of $\Bbb Z_n$
   and algorithmic approaches to it", arXiv:2505.06099 (v1), https://arxiv.org/abs/2505.06099v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2505_06099.FiniteCommRingCayley
public import Papers.arxiv_2505_06099.PackingColoring

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Packing Chromatic Number of Unitary Cayley Graphs of $\mathbb{Z}_n$

This module determines under standard Lean axioms the exact clique number, independence number,
distance-three parity structure, maximum independent-set rigidity, and packing chromatic number of
the unitary Cayley graph $G_{\mathbb{Z}_n}$ (`SimpleGraph.unitaryCayleyGraph n`) across all four
prime-factorization regimes of `arXiv:2505.06099v1`, unifies them into the closed-form identity
$\chi_\rho(G_{\mathbb{Z}_n}) = n - n / \mathrm{minFac}(n) + 1$ for all $n \ge 2$, provides formal
counterexample witnesses for the two Section 2 errata items, and verifies all five exact benchmark
evaluations in Table 2:

1. **Clique and independence numbers of $G_{\mathbb{Z}_n}$**: for every $n \ge 2$,
   $\omega(G_{\mathbb{Z}_n}) = \mathrm{minFac}(n)$ and
   $\alpha(G_{\mathbb{Z}_n}) = n / \mathrm{minFac}(n)$ via modular projection onto
   $\mathbb{Z}_{\mathrm{minFac}(n)}$ and translational double counting, specializing under a prime
   factorization $n = \prod_{i=1}^t p_i^{r_i}$ ($p_1 < \dots < p_t$) to $\mathrm{minFac}(n) = p_1$
   and $\alpha(G_{\mathbb{Z}_n}) = p_1^{r_1 - 1} p_2^{r_2} \cdots p_t^{r_t}$.
2. **Prime, prime-power, and odd composite regimes**: $\chi_\rho(G_{\mathbb{Z}_p}) = p$ for prime
   $p$, $\chi_\rho(G_{\mathbb{Z}_{p^r}}) = p^r - p^{r-1} + 1$ for prime $p$ and $r > 1$, and
   $\chi_\rho(G_{\mathbb{Z}_n}) = p_1^{r_1 - 1} p_2^{r_2} \cdots p_t^{r_t} (p_1 - 1) + 1$ for
   $t > 1$ and $3 \le p_1 < \dots < p_t$.
3. **Even composite regime and bipartition rigidity**: for $n = p_1^{r_1} \cdots p_t^{r_t}$ with
   $t > 1$, $p_1 = 2$, and $p_1 < \dots < p_t$, non-adjacent vertices lie at distance $3$ if and
   only if their canonical representatives have opposite parity (`evenResidueSet` vs.
   `oddResidueSet`), every $2$-packing has size at most $2$, every $i$-packing ($i \ge 3$) has size
   at most $1$, every maximum independent set of size $n / 2$ equals `evenResidueSet n` or
   `oddResidueSet n`, and $\chi_\rho(G_{\mathbb{Z}_n}) =
   p_1^{r_1 - 1} p_2^{r_2} \cdots p_t^{r_t} (p_1 - 1) + 1 = n / 2 + 1$.
4. **Unified formulas, errata witnesses, and Table 2 benchmarks**: unified factored and
   $\mathrm{minFac}$ formulas for all $n \ge 2$, explicit disproof witnesses for $n = 6$ and
   $n = 15$, and exact values for $G_{\mathbb{Z}_5}$, $G_{\mathbb{Z}_{16}}$, $G_{\mathbb{Z}_{21}}$,
   $G_{\mathbb{Z}_{27}}$, and $G_{\mathbb{Z}_{45}}$.

## Main declarations (in `namespace Papers.arxiv_2505_06099`)

* **Clique and independence numbers**: `zmodFactorizationRingEquiv_natCast_apply`,
  `zmodFactorizationRingEquiv_apply`, `cliqueNum_unitaryCayleyGraph`,
  `indepNum_unitaryCayleyGraph`, `minFac_eq_of_factorization`,
  `indepNum_unitaryCayleyGraph_of_factorization`.
* **Prime, prime-power, and odd composite regimes**:
  `packingChromaticNumber_unitaryCayleyGraph_of_prime`,
  `packingChromaticNumber_unitaryCayleyGraph_prime_pow`,
  `packingChromaticNumber_unitaryCayleyGraph_odd_composite`.
* **Even composite distance-three parity, rigidity, and repaired formula**: `evenResidueSet`,
  `oddResidueSet`, `edist_unitaryCayleyGraph_eq_two_of_mod_two_eq_even_composite`,
  `edist_unitaryCayleyGraph_eq_three_of_mod_two_ne_even_composite`,
  `edist_unitaryCayleyGraph_eq_three_iff_of_even_composite`,
  `ncard_le_two_of_isIPacking_two_even_composite`,
  `ncard_le_one_of_isIPacking_three_le_even_composite`,
  `eq_evenResidueSet_or_eq_oddResidueSet_of_isIndepSet_ncard_eq_half`,
  `packingChromaticNumber_unitaryCayleyGraph_even_composite`.
* **Unified formulas and errata witnesses**:
  `packingChromaticNumber_unitaryCayleyGraph_of_factorization`,
  `packingChromaticNumber_unitaryCayleyGraph`, `unitaryCayleyGraphSixIsoCycleGraphSix`,
  `packingChromaticNumber_unitaryCayleyGraph_six`, `packingChromaticNumber_cycleGraph_six`,
  `even_composite_six_counterexample`,
  `packingChromaticNumber_unitaryCayleyGraph_ne_unrepaired_even_composite`,
  `odd_composite_fifteen_first_coord_indepSet_counterexample`.
* **Table 2 benchmarks**: `packingChromaticNumber_unitaryCayleyGraph_five`,
  `packingChromaticNumber_unitaryCayleyGraph_sixteen`,
  `packingChromaticNumber_unitaryCayleyGraph_twentyOne`,
  `packingChromaticNumber_unitaryCayleyGraph_twentySeven`,
  `packingChromaticNumber_unitaryCayleyGraph_fortyFive`.

## Source correspondence

Corresponds to `pc-Cayley-algorithms-submit.tex`
(`arXiv:2505.06099v1`):
* Section 2, prime and prime-power cases (lines 168, 178–183):
  `packingChromaticNumber_unitaryCayleyGraph_of_prime`,
  `packingChromaticNumber_unitaryCayleyGraph_prime_pow`.
* Section 2, Theorem 2.6 (`\label{33}`, lines 186–200): `indepNum_unitaryCayleyGraph`,
  `indepNum_unitaryCayleyGraph_of_factorization`,
  `packingChromaticNumber_unitaryCayleyGraph_odd_composite`.
* Section 2, Theorem 2.7 (`\label{4}`, lines 204–210, repaired):
  `edist_unitaryCayleyGraph_eq_three_iff_of_even_composite`,
  `ncard_le_two_of_isIPacking_two_even_composite`,
  `ncard_le_one_of_isIPacking_three_le_even_composite`,
  `eq_evenResidueSet_or_eq_oddResidueSet_of_isIndepSet_ncard_eq_half`,
  `packingChromaticNumber_unitaryCayleyGraph_even_composite`.
* Section 4.1, Table 2 (`\label{Tab2}`, lines 376–389):
  `packingChromaticNumber_unitaryCayleyGraph_five`,
  `packingChromaticNumber_unitaryCayleyGraph_sixteen`,
  `packingChromaticNumber_unitaryCayleyGraph_twentyOne`,
  `packingChromaticNumber_unitaryCayleyGraph_twentySeven`,
  `packingChromaticNumber_unitaryCayleyGraph_fortyFive`.

## Formalization Notes

1. **Statement discrepancy in Theorem 2.7 (`\label{4}`, line 205 of `arXiv:2505.06099v1`)**:
   For $n = p_1^{r_1} \cdots p_t^{r_t}$ with $t > 1$, $p_1 = 2$, and $p_1 < \dots < p_t$, the
   compiled statement writes $\chi_\rho(G_{\mathbb{Z}_n}) =
   p_1^{r_1 - 1} p_2^{r_2} \cdots p_t^{r_t} (p_1 - 1)$ ($= n / 2$), omitting $+ 1$. Because every
   maximum independent set of size $n / 2$ in $G_{\mathbb{Z}_n}$ is one of the two parity classes
   (`evenResidueSet n` or `oddResidueSet n`), any disjoint $2$-packing lies in the opposite parity
   class where distinct vertices have distance $2$, forcing $|V_2| \le 1$ whenever $|V_1| = n / 2$
   (while $|V_1| \le n / 2 - 1$ and $|V_2| \le 2$ otherwise). Thus $|V_1| + |V_2| \le n / 2 + 1$ in
   every packing coloring, yielding the sharp repaired value $\chi_\rho(G_{\mathbb{Z}_n}) =
   p_1^{r_1 - 1} p_2^{r_2} \cdots p_t^{r_t} (p_1 - 1) + 1 = n / 2 + 1$
   (`packingChromaticNumber_unitaryCayleyGraph_even_composite`). On $n = 6 = 2 \cdot 3$,
   $G_{\mathbb{Z}_6} \cong C_6$ has $\chi_\rho(G_{\mathbb{Z}_6}) = 4 \ne 3$
   (`even_composite_six_counterexample`), and the unrepaired expression differs from the true
   packing chromatic number for every even composite $n$
   (`packingChromaticNumber_unitaryCayleyGraph_ne_unrepaired_even_composite`).
2. **Proof-step note in Theorem 2.6 (`\label{33}`, line 198 of `arXiv:2505.06099v1`)**:
   Line 198 argues that an arbitrary independent set $S$ of $G_{\mathbb{Z}_n}$ admits at most
   $p_1^{r_1 - 1}$ possibilities for the first coordinate in
   $\mathbb{Z}_{p_1^{r_1}} \times \dots \times \mathbb{Z}_{p_t^{r_t}}$. When $t \ge 2$, fixing a
   second-factor coset leaves the first coordinate unrestricted: for $n = 15 = 3^1 \cdot 5^1$, the
   multiples of $5$ in $\mathbb{Z}_{15}$ form an independent set whose first-coordinate image in
   $\mathbb{Z}_3$ has size $3 > 3^{1 - 1} = 1$
   (`odd_composite_fifteen_first_coord_indepSet_counterexample`). The conclusion
   $\alpha(G_{\mathbb{Z}_n}) = p_1^{r_1 - 1} p_2^{r_2} \cdots p_t^{r_t}$ and Theorem 2.6 itself
   remain valid and are proved via translational clique double counting
   (`indepNum_unitaryCayleyGraph`, `packingChromaticNumber_unitaryCayleyGraph_odd_composite`).
-/

@[expose] public section

namespace Papers.arxiv_2505_06099

/-! ### 1. Clique Number, Independence Number, and Prime-Factorization Formula -/

section CliqueAndIndependence

private lemma two_le_of_prime_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) :
    2 ≤ n := by
  subst hn
  let i₀ : Fin t := ⟨0, ht⟩
  exact ((hp i₀).two_le.trans (Nat.le_self_pow (hr i₀).ne' (p i₀))).trans
    (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (r i))
      (Finset.dvd_prod_of_mem (fun i ↦ p i ^ r i) (Finset.mem_univ i₀)))

private lemma six_le_of_even_composite_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 1 < t) (hp : ∀ i, (p i).Prime) (hp0 : p ⟨0, by omega⟩ = 2) (hmono : StrictMono p)
    (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) :
    6 ≤ n := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi₀₁ : i₀ < i₁ := by change (0 : ℕ) < 1; omega
  have hp1_gt : 2 < p i₁ := hp0 ▸ hmono hi₀₁
  have hf0 : 2 ≤ p i₀ ^ r i₀ := hp0 ▸ Nat.le_self_pow (hr i₀).ne' 2
  have hf1 : 3 ≤ p i₁ ^ r i₁ :=
    (show 3 ≤ p i₁ by omega).trans (Nat.le_self_pow (hr i₁).ne' (p i₁))
  have hpair_dvd : p i₀ ^ r i₀ * p i₁ ^ r i₁ ∣ n := by
    rw [hn, ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ r i) (Finset.mem_univ i₀)]
    exact mul_dvd_mul_left (p i₀ ^ r i₀) (Finset.dvd_prod_of_mem (fun i ↦ p i ^ r i)
      (Finset.mem_erase.mpr ⟨hi₀₁.ne', Finset.mem_univ i₁⟩))
  have hn_pos : 0 < n := by have := two_le_of_prime_factorization (by omega) hp hr hn; omega
  exact (show 6 ≤ p i₀ ^ r i₀ * p i₁ ^ r i₁ by nlinarith).trans (Nat.le_of_dvd hn_pos hpair_dvd)

/-- Evaluating `zmodFactorizationRingEquiv` on a natural-number cast `(k : ZMod n)` at coordinate
`i` yields `(k : ZMod (p i ^ r i))`. -/
@[simp, grind =]
theorem zmodFactorizationRingEquiv_natCast_apply {t n : ℕ} {p r : Fin t → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hn : n = ∏ i, p i ^ r i)
    (k : ℕ) (i : Fin t) :
    zmodFactorizationRingEquiv hp hmono hn (k : ZMod n) i = (k : ZMod (p i ^ r i)) := by
  rw [map_natCast]; rfl

/-- Evaluating `zmodFactorizationRingEquiv` on `x : ZMod n` (`0 < t`) at coordinate `i` reduces its
canonical representative `x.val` modulo `p i ^ r i`. -/
theorem zmodFactorizationRingEquiv_apply {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (x : ZMod n) (i : Fin t) :
    zmodFactorizationRingEquiv hp hmono hn x i = (x.val : ZMod (p i ^ r i)) := by
  have : NeZero n := ⟨by have := two_le_of_prime_factorization ht hp hr hn; omega⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact zmodFactorizationRingEquiv_natCast_apply hp hmono hn x.val i

private lemma coprime_of_pos_of_lt_minFac {n d : ℕ} (hd0 : 0 < d) (hd : d < n.minFac) :
    d.Coprime n := by
  rw [Nat.Coprime]
  by_contra hne1
  let q := (d.gcd n).minFac
  have hq : q.Prime := Nat.minFac_prime hne1
  have hqd : q ∣ d := (Nat.minFac_dvd (d.gcd n)).trans (Nat.gcd_dvd_left d n)
  have hqn : q ∣ n := (Nat.minFac_dvd (d.gcd n)).trans (Nat.gcd_dvd_right d n)
  have hle1 : n.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
  have hle2 : q ≤ d := Nat.le_of_dvd hd0 hqd
  omega

private lemma adj_add_natCast_of_lt_minFac {n : ℕ} (hn : 2 ≤ n) (g : ZMod n)
    {j k : Fin n.minFac} (hjk : j ≠ k) :
    (SimpleGraph.unitaryCayleyGraph n).Adj (g + (j.val : ZMod n)) (g + (k.val : ZMod n)) := by
  have hstep : ∀ {a b : ℕ}, a < b → b < n.minFac →
      (SimpleGraph.unitaryCayleyGraph n).Adj (g + (b : ZMod n)) (g + (a : ZMod n)) := by
    intro a b hab hbp
    rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega)]
    have hdiff : (g + (b : ZMod n)) - (g + (a : ZMod n)) = ((b - a : ℕ) : ZMod n) := by
      rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hab.le]
    rw [hdiff, ZMod.isUnit_iff_coprime]
    exact coprime_of_pos_of_lt_minFac (by omega) (by omega)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · exact (hstep hlt k.isLt).symm
  · exact hstep hgt j.isLt

/-- For every integer $n \ge 2$, the clique number of $G_{\mathbb{Z}_n}$ equals the least prime
factor $\mathrm{minFac}(n)$. -/
theorem cliqueNum_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).cliqueNum = n.minFac := by
  have : NeZero n := ⟨by omega⟩
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_le : p ≤ n := Nat.minFac_le (by omega)
  have : Nontrivial (ZMod p) := ZMod.nontrivial_of_two_le hp.two_le
  refine Nat.cast_injective (R := ℕ∞) ?_
  rw [← SimpleGraph.ecliqueNum_eq_natCast_cliqueNum]
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.ecliqueNum_le_iff.mpr fun S hS ↦ ?_
    let π : ZMod n →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
    have hinj : Set.InjOn π (S : Set (ZMod n)) := fun x hx y hy hxy ↦ by
      by_contra hne
      have hu : IsUnit (π (x - y)) := (hS hx hy hne).2.map π
      rw [map_sub, hxy, sub_self] at hu; exact not_isUnit_zero hu
    classical
    have hcard : S.card ≤ p := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_univ _).trans_eq (ZMod.card p)
    exact Nat.cast_le.mpr hcard
  · let emb : Fin p ↪ ZMod n :=
      { toFun := fun k ↦ (k.val : ZMod n)
        inj' := fun j k hjk ↦ Fin.ext <| by
          have hv := congrArg ZMod.val hjk
          rwa [ZMod.val_natCast_of_lt (j.isLt.trans_le hp_le),
            ZMod.val_natCast_of_lt (k.isLt.trans_le hp_le)] at hv }
    let K : Finset (ZMod n) := Finset.univ.map emb
    have hK_cl : (SimpleGraph.unitaryCayleyGraph n).IsClique (K : Set (ZMod n)) := by
      intro x hx y hy hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨j, -, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨k, -, rfl⟩
      have hadj := adj_add_natCast_of_lt_minFac hn 0 (fun h ↦ hne (congrArg emb h))
      rwa [zero_add, zero_add] at hadj
    simpa [K, p] using hK_cl.card_le_ecliqueNum

/-- For every integer $n \ge 2$, the independence number of $G_{\mathbb{Z}_n}$ equals
$n / \mathrm{minFac}(n)$. -/
theorem indepNum_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).indepNum = n / n.minFac := by
  have : NeZero n := ⟨by omega⟩
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have : Nontrivial (ZMod p) := ZMod.nontrivial_of_two_le hp.two_le
  refine Nat.cast_injective (R := ℕ∞) ?_
  rw [← SimpleGraph.eindepNum_eq_natCast_indepNum]
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.eindepNum_le_iff.mpr fun S hS ↦ ?_
    classical
    let F : ZMod n → Finset (Fin p) :=
      fun g ↦ Finset.univ.filter (fun k : Fin p ↦ g + (k.val : ZMod n) ∈ S)
    have hF_le : ∀ g : ZMod n, (F g).card ≤ 1 := fun g ↦
      Finset.card_le_one.mpr fun j hj k hk ↦ by
        by_contra hjk
        have hadj := adj_add_natCast_of_lt_minFac hn g hjk
        exact hS (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 hadj.ne hadj
    have hsum_eq : (∑ g : ZMod n, (F g).card) = p * S.card := by
      have hshift : ∀ k : Fin p,
          (∑ g : ZMod n, if g + (k.val : ZMod n) ∈ S then 1 else 0) = S.card := fun k ↦
        (Equiv.sum_comp (Equiv.addRight (k.val : ZMod n))
          (fun x ↦ if x ∈ S then 1 else 0)).trans (by rw [← Finset.card_filter]; simp)
      calc
        (∑ g : ZMod n, (F g).card)
          = ∑ g : ZMod n, ∑ k : Fin p, if g + (k.val : ZMod n) ∈ S then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
        _ = ∑ k : Fin p, ∑ g : ZMod n, if g + (k.val : ZMod n) ∈ S then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ _k : Fin p, S.card := Finset.sum_congr rfl fun k _ ↦ hshift k
        _ = p * S.card := by simp
    have hmul_le : S.card * p ≤ n := by
      rw [mul_comm, ← hsum_eq]
      exact (Finset.sum_le_sum fun g _ ↦ hF_le g).trans_eq (by simp [ZMod.card])
    exact Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hp.pos).mpr hmul_le)
  · let q := n / p
    have hpq : p * q = n := Nat.mul_div_cancel' hp_dvd
    let emb : Fin q ↪ ZMod n :=
      { toFun := fun m ↦ ((m.val * p : ℕ) : ZMod n)
        inj' := fun m₁ m₂ hm ↦ by
          have hv := congrArg ZMod.val hm
          have hlt : ∀ m : Fin q, m.val * p < n := fun m ↦ by
            simpa [mul_comm, hpq] using Nat.mul_lt_mul_of_pos_right m.isLt hp.pos
          rw [ZMod.val_natCast_of_lt (hlt m₁), ZMod.val_natCast_of_lt (hlt m₂)] at hv
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp.pos hv) }
    let S₀ : Finset (ZMod n) := Finset.univ.map emb
    have hS₀_ind : (SimpleGraph.unitaryCayleyGraph n).IsIndepSet (S₀ : Set (ZMod n)) := by
      let π : ZMod n →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
      intro x hx y hy _ hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, -, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, -, rfl⟩
      have hu : IsUnit (π (emb a - emb b)) := hadj.2.map π
      have hπ : ∀ m : Fin q, π (emb m) = 0 := fun m ↦ by
        change π ((m.val * p : ℕ) : ZMod n) = 0
        rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [map_sub, hπ a, hπ b, sub_self] at hu; exact not_isUnit_zero hu
    have hS₀_card : S₀.card = n / p := by simp [S₀, q]
    exact hS₀_card ▸ hS₀_ind.card_le_eindepNum

/-- For a prime-power factorization $n = \prod_{i=0}^{t-1} p_i^{r_i}$ with $0 < t$, strictly
increasing primes $p$, and positive exponents $r_i > 0$, the least prime factor $\mathrm{minFac}(n)$
is $p_0$. -/
theorem minFac_eq_of_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    n.minFac = p ⟨0, ht⟩ := by
  have hn2 : 2 ≤ n := two_le_of_prime_factorization ht hp hr hn
  let i₀ : Fin t := ⟨0, ht⟩
  have hp0_dvd : p i₀ ∣ n := hn ▸ (dvd_pow_self (p i₀) (hr i₀).ne').trans
    (Finset.dvd_prod_of_mem (fun i ↦ p i ^ r i) (Finset.mem_univ i₀))
  refine le_antisymm (Nat.minFac_le_of_dvd (hp i₀).two_le hp0_dvd) ?_
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd_s : ∀ s : Finset (Fin t), n.minFac ∣ ∏ i ∈ s, p i ^ r i →
      ∃ i ∈ s, n.minFac ∣ p i ^ r i := by
    classical
    intro s; induction s using Finset.induction with
    | empty => exact fun h1 ↦ False.elim (hmf_prime.not_dvd_one h1)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]; intro hmul
      exact (hmf_prime.dvd_mul.mp hmul).elim (fun hda ↦ ⟨a, Finset.mem_insert_self a s, hda⟩)
        fun hds ↦ let ⟨i, his, hdi⟩ := ih hds; ⟨i, Finset.mem_insert_of_mem his, hdi⟩
  obtain ⟨i, -, hi_dvd⟩ := hdvd_s Finset.univ (hn ▸ Nat.minFac_dvd n)
  have hmf_eq : n.minFac = p i :=
    ((Nat.dvd_prime (hp i)).mp (hmf_prime.dvd_of_dvd_pow hi_dvd)).resolve_left hmf_prime.ne_one
  exact hmf_eq ▸ hmono.monotone (show (⟨0, ht⟩ : Fin t) ≤ i from Nat.zero_le i.val)

/-- Under a prime-power factorization $n = \prod_{i=0}^{t-1} p_i^{r_i}$ with $0 < t$,
$p_0 < \dots < p_{t-1}$, and $0 < r_i$, the independence number of $G_{\mathbb{Z}_n}$ equals
$p_0^{r_0 - 1} \prod_{i \ne 0} p_i^{r_i}$. -/
theorem indepNum_unitaryCayleyGraph_of_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    (SimpleGraph.unitaryCayleyGraph n).indepNum =
      p ⟨0, ht⟩ ^ (r ⟨0, ht⟩ - 1) * ∏ i ∈ Finset.univ.erase ⟨0, ht⟩, p i ^ r i := by
  have hn2 : 2 ≤ n := two_le_of_prime_factorization ht hp hr hn
  let i₀ : Fin t := ⟨0, ht⟩
  rw [indepNum_unitaryCayleyGraph hn2, minFac_eq_of_factorization ht hp hmono hr hn]
  have hn_split : n = p i₀ * (p i₀ ^ (r i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, p i ^ r i) := by
    rw [hn, ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ r i) (Finset.mem_univ i₀)]
    have hpow : p i₀ ^ r i₀ = p i₀ * p i₀ ^ (r i₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hr i₀), pow_succ']
    rw [hpow, mul_assoc]
  change n / p i₀ = p i₀ ^ (r i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, p i ^ r i
  rw [hn_split, Nat.mul_div_right _ (hp i₀).pos]

private lemma factorization_sub_indep_eq {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) :
    n - p ⟨0, ht⟩ ^ (r ⟨0, ht⟩ - 1) * (∏ i ∈ Finset.univ.erase ⟨0, ht⟩, p i ^ r i) =
      p ⟨0, ht⟩ ^ (r ⟨0, ht⟩ - 1) *
        (∏ i ∈ Finset.univ.erase ⟨0, ht⟩, p i ^ r i) * (p ⟨0, ht⟩ - 1) := by
  let i₀ : Fin t := ⟨0, ht⟩
  let M : ℕ := ∏ i ∈ Finset.univ.erase i₀, p i ^ r i
  have hn_eq : n = p i₀ ^ (r i₀ - 1) * M * p i₀ := by
    rw [hn, ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ r i) (Finset.mem_univ i₀)]
    have hpow : p i₀ ^ r i₀ = p i₀ ^ (r i₀ - 1) * p i₀ := by
      conv_lhs => rw [← Nat.sub_add_cancel (hr i₀), pow_succ]
    rw [hpow]; ring
  change n - p i₀ ^ (r i₀ - 1) * M = p i₀ ^ (r i₀ - 1) * M * (p i₀ - 1)
  rw [hn_eq, Nat.mul_sub_left_distrib, mul_one]

end CliqueAndIndependence

/-! ### 2. Prime and Proper Prime-Power Regimes -/

section PrimeAndPrimePower

/-- For any prime $p$, the unitary Cayley graph $G_{\mathbb{Z}_p}$ is complete and has packing
chromatic number $p$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_of_prime {p : ℕ} (hp : p.Prime) :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph p) = p := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_of_two_le hp.two_le
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph,
    unitaryCayley_eq_top_iff_isField.mpr (ZMod.isField_iff_prime.mpr hp),
    packingChromaticNumber_top, ZMod.card]

/-- For any prime $p$ and exponent $r > 1$, the unitary Cayley graph $G_{\mathbb{Z}_{p^r}}$ has
packing chromatic number $p^r - p^{r - 1} + 1$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_prime_pow {p r : ℕ} (hp : p.Prime)
    (hr : 1 < r) :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph (p ^ r)) =
      p ^ r - p ^ (r - 1) + 1 := by
  rw [packingChromaticNumber_congr (unitaryCayleyGraphPrimePowIso hp (by omega))]
  have hpow2 : 2 ≤ p ^ (r - 1) := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  rw [packingChromaticNumber_completeEquipartiteGraph hp.two_le hpow2]
  have hmul : p * p ^ (r - 1) = p ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hmul]

end PrimeAndPrimePower

/-! ### 3. Odd Composite Regime -/

section OddComposite

/-- For an odd composite modulus $n = \prod_{i=0}^{t-1} p_i^{r_i}$ with $t > 1$,
$3 \le p_0 < \dots < p_{t-1}$, and $0 < r_i$, the packing chromatic number of $G_{\mathbb{Z}_n}$
equals $p_0^{r_0 - 1} (\prod_{i \ne 0} p_i^{r_i}) (p_0 - 1) + 1$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_odd_composite {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 1 < t) (hp : ∀ i, (p i).Prime) (hp0 : 3 ≤ p ⟨0, by omega⟩) (hmono : StrictMono p)
    (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph n) =
      p ⟨0, by omega⟩ ^ (r ⟨0, by omega⟩ - 1) *
        (∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, p i ^ r i) *
        (p ⟨0, by omega⟩ - 1) + 1 := by
  have ht_pos : 0 < t := by omega
  have hn2 : 2 ≤ n := two_le_of_prime_factorization ht_pos hp hr hn
  have : NeZero n := ⟨by omega⟩
  have hdiam : (SimpleGraph.unitaryCayleyGraph n).diam = 2 :=
    diam_unitaryCayleyGraph_of_factorization_two_le_three_le ht_pos hp hmono hr hn (by omega) hp0
  rw [packingChromaticNumber_eq_card_sub_indepNum_add_one_of_diam_eq_two _ hdiam, ZMod.card,
    indepNum_unitaryCayleyGraph_of_factorization ht_pos hp hmono hr hn,
    factorization_sub_indep_eq ht_pos hr hn]

end OddComposite

/-! ### 4. Even Composite Regime: Parity Bipartition, Distance-3 Structure, and Rigidity -/

section EvenComposite

/-- The subset of `ZMod n` consisting of residues whose canonical representative `x.val` is even. -/
def evenResidueSet (n : ℕ) : Set (ZMod n) :=
  {x : ZMod n | x.val % 2 = 0}

/-- Definitional expansion of `evenResidueSet`. -/
theorem evenResidueSet_def (n : ℕ) :
    evenResidueSet n = {x : ZMod n | x.val % 2 = 0} := rfl

@[simp, grind =]
theorem mem_evenResidueSet {n : ℕ} {x : ZMod n} :
    x ∈ evenResidueSet n ↔ x.val % 2 = 0 := Iff.rfl

/-- The subset of `ZMod n` consisting of residues whose canonical representative `x.val` is odd. -/
def oddResidueSet (n : ℕ) : Set (ZMod n) :=
  {x : ZMod n | x.val % 2 = 1}

/-- Definitional expansion of `oddResidueSet`. -/
theorem oddResidueSet_def (n : ℕ) :
    oddResidueSet n = {x : ZMod n | x.val % 2 = 1} := rfl

@[simp, grind =]
theorem mem_oddResidueSet {n : ℕ} {x : ZMod n} :
    x ∈ oddResidueSet n ↔ x.val % 2 = 1 := Iff.rfl

/-- `evenResidueSet n` and `oddResidueSet n` are disjoint for every `n`. -/
theorem disjoint_evenResidueSet_oddResidueSet (n : ℕ) :
    Disjoint (evenResidueSet n) (oddResidueSet n) := by
  refine Set.disjoint_left.mpr fun x hxe hxo ↦ ?_
  rw [mem_evenResidueSet] at hxe; rw [mem_oddResidueSet] at hxo; omega

/-- `evenResidueSet n` and `oddResidueSet n` cover `ZMod n` for every `n`. -/
@[simp]
theorem evenResidueSet_union_oddResidueSet (n : ℕ) :
    evenResidueSet n ∪ oddResidueSet n = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_evenResidueSet, mem_oddResidueSet, Set.mem_univ, iff_true]; omega

/-- The complement of `evenResidueSet n` in `ZMod n` is `oddResidueSet n`. -/
@[simp]
theorem compl_evenResidueSet (n : ℕ) : (evenResidueSet n)ᶜ = oddResidueSet n := by
  ext x; simp only [Set.mem_compl_iff, mem_evenResidueSet, mem_oddResidueSet]; omega

/-- The complement of `oddResidueSet n` in `ZMod n` is `evenResidueSet n`. -/
@[simp]
theorem compl_oddResidueSet (n : ℕ) : (oddResidueSet n)ᶜ = evenResidueSet n := by
  rw [← compl_evenResidueSet, compl_compl]

/-- For every positive even modulus $n$, `evenResidueSet n` has cardinality $n / 2$. -/
theorem ncard_evenResidueSet {n : ℕ} (hn : 0 < n) (hdvd : 2 ∣ n) :
    (evenResidueSet n).ncard = n / 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  let q := n / 2
  have h2q : 2 * q = n := Nat.mul_div_cancel' hdvd
  let f : Fin q → ZMod n := fun k ↦ ((2 * k.val : ℕ) : ZMod n)
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hv := congrArg ZMod.val hk
    rw [ZMod.val_natCast_of_lt (by omega : 2 * k₁.val < n),
      ZMod.val_natCast_of_lt (by omega : 2 * k₂.val < n)] at hv
    exact Fin.ext (by omega)
  have hrange : Set.range f = evenResidueSet n := by
    ext x; simp only [Set.mem_range, mem_evenResidueSet]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨k, rfl⟩; dsimp only [f]
      rw [ZMod.val_natCast_of_lt (by omega : 2 * k.val < n)]; omega
    · have hlt : x.val < n := x.val_lt
      refine ⟨⟨x.val / 2, by omega⟩, ?_⟩; dsimp only [f]
      rw [show 2 * (x.val / 2) = x.val by omega, ZMod.natCast_zmod_val]
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

/-- For every positive even modulus $n$, `oddResidueSet n` has cardinality $n / 2$. -/
theorem ncard_oddResidueSet {n : ℕ} (hn : 0 < n) (hdvd : 2 ∣ n) :
    (oddResidueSet n).ncard = n / 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsum : (evenResidueSet n).ncard + (oddResidueSet n).ncard = n := by
    rw [← Set.ncard_union_eq (disjoint_evenResidueSet_oddResidueSet n),
      evenResidueSet_union_oddResidueSet, Set.ncard_univ, Nat.card_zmod]
  rw [ncard_evenResidueSet hn hdvd] at hsum
  have h2q : 2 * (n / 2) = n := Nat.mul_div_cancel' hdvd
  omega

private lemma castHom_zmod_two_val {n : ℕ} [NeZero n] (hdvd : 2 ∣ n) (x : ZMod n) :
    (ZMod.castHom hdvd (ZMod 2) x).val = x.val % 2 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.val_natCast]

private lemma castHom_zmod_two_sub_eq_one_of_adj {n : ℕ} (hdvd : 2 ∣ n)
    {x y : ZMod n} (hadj : (SimpleGraph.unitaryCayleyGraph n).Adj x y) :
    ZMod.castHom hdvd (ZMod 2) y = ZMod.castHom hdvd (ZMod 2) x + 1 := by
  let π₂ : ZMod n →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
  have h1 : π₂ (x - y) = 1 := (by decide : ∀ a : ZMod 2, IsUnit a → a = 1) _ (hadj.2.map π₂)
  rw [map_sub] at h1
  exact (by decide : ∀ a b : ZMod 2, a - b = 1 → b = a + 1) (π₂ x) (π₂ y) h1

/-- For an even modulus $n \ge 2$, adjacent vertices in $G_{\mathbb{Z}_n}$ have opposite canonical
parities (`x.val % 2 ≠ y.val % 2`). -/
theorem mod_two_ne_of_adj_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) (hdvd : 2 ∣ n)
    {x y : ZMod n} (hadj : (SimpleGraph.unitaryCayleyGraph n).Adj x y) :
    x.val % 2 ≠ y.val % 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [← castHom_zmod_two_val hdvd x, ← castHom_zmod_two_val hdvd y,
    castHom_zmod_two_sub_eq_one_of_adj hdvd hadj]
  exact (by decide : ∀ a : ZMod 2, a.val ≠ (a + 1).val) _

/-- For an even modulus $n \ge 2$, `evenResidueSet n` is an independent set in
$G_{\mathbb{Z}_n}$. -/
theorem isIndepSet_evenResidueSet {n : ℕ} (hn : 2 ≤ n) (hdvd : 2 ∣ n) :
    (SimpleGraph.unitaryCayleyGraph n).IsIndepSet (evenResidueSet n) :=
  fun _ hx _ hy _ hadj ↦ mod_two_ne_of_adj_unitaryCayleyGraph hn hdvd hadj (hx.trans hy.symm)

/-- For an even modulus $n \ge 2$, `oddResidueSet n` is an independent set in $G_{\mathbb{Z}_n}$. -/
theorem isIndepSet_oddResidueSet {n : ℕ} (hn : 2 ≤ n) (hdvd : 2 ∣ n) :
    (SimpleGraph.unitaryCayleyGraph n).IsIndepSet (oddResidueSet n) :=
  fun _ hx _ hy _ hadj ↦ mod_two_ne_of_adj_unitaryCayleyGraph hn hdvd hadj (hx.trans hy.symm)

private lemma walk_castHom_zmod_two_eq {n : ℕ} (hdvd : 2 ∣ n)
    {x y : ZMod n} (w : (SimpleGraph.unitaryCayleyGraph n).Walk x y) :
    ZMod.castHom hdvd (ZMod 2) y = ZMod.castHom hdvd (ZMod 2) x + (w.length : ZMod 2) := by
  induction w with
  | nil => simp
  | cons hab _ ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, ih,
      castHom_zmod_two_sub_eq_one_of_adj hdvd hab]; ring

private lemma zmod_prime_pow_isUnit_iff {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (u : ZMod (p ^ r)) :
    IsUnit u ↔ ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p) u ≠ 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_of_two_le hp.two_le
  refine ⟨fun hu h0 ↦ not_isUnit_zero (h0 ▸ hu.map (ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p))),
    fun hne ↦ ?_⟩
  rw [← ZMod.natCast_zmod_val u] at hne ⊢
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hne
  exact (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hne).symm.pow_right r)

private lemma exists_nat_ne_mod_three_le {p : ℕ} (hp : 3 ≤ p) (a b : ℕ) :
    ∃ c : ℕ, (c : ZMod p) ≠ (a : ZMod p) ∧ (c : ZMod p) ≠ (b : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  classical
  let s : Finset (ZMod p) := {(a : ZMod p), (b : ZMod p)}
  have hs_le : s.card ≤ 2 := Finset.card_le_two
  have hpos : 0 < (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, ZMod.card]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff] at hw
  simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨w.val, by simpa [ZMod.natCast_zmod_val] using hw.2⟩

private lemma two_dvd_of_even_composite {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 1 < t) (hp0 : p ⟨0, by omega⟩ = 2) (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) :
    2 ∣ n := by
  let i₀ : Fin t := ⟨0, by omega⟩
  have hd0 : 2 ∣ p i₀ ^ r i₀ := by
    change 2 ∣ p ⟨0, by omega⟩ ^ r i₀; rw [hp0]; exact dvd_pow_self 2 (hr i₀).ne'
  exact hn ▸ hd0.trans (Finset.dvd_prod_of_mem (fun i ↦ p i ^ r i) (Finset.mem_univ i₀))

/-- In the even composite regime ($t > 1$, $p_0 = 2$), any two distinct residues $x \ne y$ of the
same canonical parity satisfy $\mathrm{edist}_{G_{\mathbb{Z}_n}}(x, y) = 2$. -/
theorem edist_unitaryCayleyGraph_eq_two_of_mod_two_eq_even_composite {t n : ℕ}
    {p r : Fin t → ℕ} (ht : 1 < t) (hp : ∀ i, (p i).Prime) (hp0 : p ⟨0, by omega⟩ = 2)
    (hmono : StrictMono p) (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i)
    {x y : ZMod n} (hne : x ≠ y) (hpar : x.val % 2 = y.val % 2) :
    (SimpleGraph.unitaryCayleyGraph n).edist x y = 2 := by
  have ht_pos : 0 < t := by omega
  have hn6 : 6 ≤ n := six_le_of_even_composite_factorization ht hp hp0 hmono hr hn
  have hdvd2 : 2 ∣ n := two_dvd_of_even_composite ht hp0 hr hn
  have hnadj : ¬ (SimpleGraph.unitaryCayleyGraph n).Adj x y := fun hadj ↦
    mod_two_ne_of_adj_unitaryCayleyGraph (by omega) hdvd2 hadj hpar
  let i₀ : Fin t := ⟨0, by omega⟩
  have hex : ∀ i : Fin t, ∃ c : ℕ,
      (c : ZMod (p i)) ≠ (x.val : ZMod (p i)) ∧ (c : ZMod (p i)) ≠ (y.val : ZMod (p i)) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hxy2 : (x.val : ZMod (p i₀)) = (y.val : ZMod (p i₀)) := by
        change (x.val : ZMod (p ⟨0, by omega⟩)) = (y.val : ZMod (p ⟨0, by omega⟩)); rw [hp0]
        exact ZMod.val_injective 2 (by rw [ZMod.val_natCast, ZMod.val_natCast, hpar])
      have hne_add : ((x.val + 1 : ℕ) : ZMod (p i₀)) ≠ (x.val : ZMod (p i₀)) := by
        change ((x.val + 1 : ℕ) : ZMod (p ⟨0, by omega⟩)) ≠ (x.val : ZMod (p ⟨0, by omega⟩))
        rw [hp0, Nat.cast_add, Nat.cast_one]
        exact fun h ↦ absurd (add_left_cancel (h.trans (add_zero _).symm) : (1 : ZMod 2) = 0)
          (by decide)
      exact ⟨x.val + 1, hne_add, hxy2 ▸ hne_add⟩
    · have hi_pos : i₀ < i := by
        rw [Fin.lt_def]; have hv : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0); change 0 < i.val; omega
      have hp3 : 3 ≤ p i := by have hlt := hmono hi_pos; have hp0' : p i₀ = 2 := hp0; omega
      exact exists_nat_ne_mod_three_le hp3 x.val y.val
  classical
  choose c hcx hcy using hex
  let e := zmodFactorizationRingEquiv hp hmono hn
  let z : ZMod n := e.symm (fun i ↦ (c i : ZMod (p i ^ r i)))
  have hadj_z : ∀ w : ZMod n,
      (∀ i : Fin t, (c i : ZMod (p i)) ≠ (w.val : ZMod (p i))) →
        (SimpleGraph.unitaryCayleyGraph n).Adj z w := fun w hcw ↦ by
    rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega)]
    have hu_pi : IsUnit (e (z - w)) := Pi.isUnit_iff.mpr fun i ↦ by
      rw [map_sub]; change IsUnit (e z i - e w i)
      have hez : e z i = (c i : ZMod (p i ^ r i)) := by dsimp only [z]; rw [e.apply_symm_apply]
      have hew : e w i = (w.val : ZMod (p i ^ r i)) :=
        zmodFactorizationRingEquiv_apply ht_pos hp hmono hr hn w i
      rw [hez, hew, zmod_prime_pow_isUnit_iff (hp i) (hr i), map_sub, map_natCast, map_natCast,
        sub_ne_zero]
      exact hcw i
    simpa using hu_pi.map e.symm
  exact SimpleGraph.edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨z, (hadj_z x hcx).symm, (hadj_z y hcy).symm⟩⟩

/-- In the even composite regime ($t > 1$, $p_0 = 2$), any two non-adjacent residues $x, y$ of
opposite canonical parity satisfy $\mathrm{edist}_{G_{\mathbb{Z}_n}}(x, y) = 3$. -/
theorem edist_unitaryCayleyGraph_eq_three_of_mod_two_ne_even_composite
    {t n : ℕ} {p r : Fin t → ℕ} (ht : 1 < t) (hp : ∀ i, (p i).Prime)
    (hp0 : p ⟨0, by omega⟩ = 2) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) {x y : ZMod n}
    (hnadj : ¬ (SimpleGraph.unitaryCayleyGraph n).Adj x y) (hpar : x.val % 2 ≠ y.val % 2) :
    (SimpleGraph.unitaryCayleyGraph n).edist x y = 3 := by
  have ht_pos : 0 < t := by omega
  have hn6 : 6 ≤ n := six_le_of_even_composite_factorization ht hp hp0 hmono hr hn
  have : NeZero n := ⟨by omega⟩
  have hdvd2 : 2 ∣ n := two_dvd_of_even_composite ht hp0 hr hn
  have hediam : (SimpleGraph.unitaryCayleyGraph n).ediam = 3 :=
    ediam_unitaryCayleyGraph_of_factorization_two_le_eq_two ht_pos hp hmono hr hn (by omega) hp0
  have hle3 : (SimpleGraph.unitaryCayleyGraph n).edist x y ≤ 3 :=
    SimpleGraph.edist_le_ediam.trans_eq hediam
  have hne0 : (SimpleGraph.unitaryCayleyGraph n).edist x y ≠ 0 :=
    SimpleGraph.edist_eq_zero_iff.not.mpr fun h ↦ hpar (h ▸ rfl)
  have hne1 : (SimpleGraph.unitaryCayleyGraph n).edist x y ≠ 1 :=
    SimpleGraph.edist_eq_one_iff_adj.not.mpr hnadj
  have hne2 : (SimpleGraph.unitaryCayleyGraph n).edist x y ≠ 2 := fun h2 ↦ by
    obtain ⟨_, _, z, hxz, hyz⟩ := SimpleGraph.edist_eq_two_iff.mp h2
    let w : (SimpleGraph.unitaryCayleyGraph n).Walk x y :=
      SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hyz.symm SimpleGraph.Walk.nil)
    have hw := walk_castHom_zmod_two_eq hdvd2 w
    have hlen : w.length = 2 := rfl
    rw [hlen, show ((2 : ℕ) : ZMod 2) = 0 by decide, add_zero] at hw
    have hval := congrArg ZMod.val hw
    rw [castHom_zmod_two_val hdvd2 y, castHom_zmod_two_val hdvd2 x] at hval
    exact hpar hval.symm
  rcases ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle3 (ENat.natCast_lt_top 3)).ne with ⟨d, hd⟩
  rw [← hd] at hle3 hne0 hne1 hne2 ⊢
  have hd3 : d ≤ 3 := Nat.cast_le.mp hle3
  have hd0 : d ≠ 0 := fun h ↦ hne0 (by simp [h])
  have hd1 : d ≠ 1 := fun h ↦ hne1 (by simp [h])
  have hd2 : d ≠ 2 := fun h ↦ hne2 (by simp [h])
  exact congrArg Nat.cast (by omega : d = 3)

/-- Distance-three parity characterization in the even composite regime ($t > 1$, $p_0 = 2$): for
non-adjacent vertices $x, y \in \mathbb{Z}_n$, $\mathrm{edist}_{G_{\mathbb{Z}_n}}(x, y) = 3$ if and
only if $x$ and $y$ have opposite canonical parity (`x.val % 2 ≠ y.val % 2`). -/
theorem edist_unitaryCayleyGraph_eq_three_iff_of_even_composite {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 1 < t) (hp : ∀ i, (p i).Prime) (hp0 : p ⟨0, by omega⟩ = 2) (hmono : StrictMono p)
    (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) {x y : ZMod n}
    (hnadj : ¬ (SimpleGraph.unitaryCayleyGraph n).Adj x y) :
    (SimpleGraph.unitaryCayleyGraph n).edist x y = 3 ↔ x.val % 2 ≠ y.val % 2 := by
  refine ⟨fun h3 hpar ↦ ?_,
    edist_unitaryCayleyGraph_eq_three_of_mod_two_ne_even_composite ht hp hp0 hmono hr hn hnadj⟩
  rcases eq_or_ne x y with rfl | hne
  · simp at h3
  · rw [edist_unitaryCayleyGraph_eq_two_of_mod_two_eq_even_composite
      ht hp hp0 hmono hr hn hne hpar] at h3
    exact absurd h3 (by decide)

/-- In the even composite regime ($t > 1$, $p_0 = 2$), every $2$-packing in $G_{\mathbb{Z}_n}$ has
cardinality at most $2$. -/
theorem ncard_le_two_of_isIPacking_two_even_composite {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 1 < t) (hp : ∀ i, (p i).Prime) (hp0 : p ⟨0, by omega⟩ = 2) (hmono : StrictMono p)
    (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) {S : Set (ZMod n)}
    (hS : IsIPacking (SimpleGraph.unitaryCayleyGraph n) 2 S) :
    S.ncard ≤ 2 := by
  have hn6 : 6 ≤ n := six_le_of_even_composite_factorization ht hp hp0 hmono hr hn
  have : NeZero n := ⟨by omega⟩
  classical
  let parityMap : ZMod n → Fin 2 := fun x ↦ ⟨x.val % 2, Nat.mod_lt _ Nat.two_pos⟩
  have hinj : Set.InjOn parityMap (S.toFinset : Set (ZMod n)) := fun u hu v hv huv ↦ by
    by_contra hne
    have hed2 := edist_unitaryCayleyGraph_eq_two_of_mod_two_eq_even_composite
      ht hp hp0 hmono hr hn hne (congrArg Fin.val huv)
    have hge3 := hS.edist_ge (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv) hne
    rw [hed2] at hge3; exact absurd hge3 (by decide)
  rw [Set.ncard_eq_toFinset_card', ← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_univ _).trans_eq (by simp)

/-- In the even composite regime ($t > 1$, $p_0 = 2$), for every $i \ge 3$, every $i$-packing in
$G_{\mathbb{Z}_n}$ has cardinality at most $1$. -/
theorem ncard_le_one_of_isIPacking_three_le_even_composite {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 1 < t) (hp : ∀ i, (p i).Prime) (hp0 : p ⟨0, by omega⟩ = 2) (hmono : StrictMono p)
    (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) {i : ℕ} (hi : 3 ≤ i) {S : Set (ZMod n)}
    (hS : IsIPacking (SimpleGraph.unitaryCayleyGraph n) i S) :
    S.ncard ≤ 1 :=
  hS.ncard_le_one_of_ediam_le
    (ediam_unitaryCayleyGraph_of_factorization_two_le_eq_two (by omega) hp hmono hr hn
      (by omega) hp0).le hi

/-- Maximum independent-set rigidity for even moduli $n \ge 2$: every independent set
$S \subseteq \mathbb{Z}_n$ of cardinality $n / 2$ in $G_{\mathbb{Z}_n}$ is either
`evenResidueSet n` or `oddResidueSet n`. -/
theorem eq_evenResidueSet_or_eq_oddResidueSet_of_isIndepSet_ncard_eq_half {n : ℕ}
    (hn : 2 ≤ n) (hdvd : 2 ∣ n) {S : Set (ZMod n)}
    (hS : (SimpleGraph.unitaryCayleyGraph n).IsIndepSet S) (hcard : S.ncard = n / 2) :
    S = evenResidueSet n ∨ S = oddResidueSet n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_of_two_le hn
  classical
  let G := SimpleGraph.unitaryCayleyGraph n
  let s : Finset (ZMod n) := S.toFinset
  let E : Finset (ZMod n) := (evenResidueSet n).toFinset
  let O : Finset (ZMod n) := (oddResidueSet n).toFinset
  have hs_card : s.card = n / 2 := (Set.ncard_eq_toFinset_card' S).symm.trans hcard
  have hE_card : E.card = n / 2 :=
    (Set.ncard_eq_toFinset_card' _).symm.trans (ncard_evenResidueSet (by omega) hdvd)
  have hO_card : O.card = n / 2 :=
    (Set.ncard_eq_toFinset_card' _).symm.trans (ncard_oddResidueSet (by omega) hdvd)
  have hEO_disj : Disjoint E O :=
    Set.disjoint_toFinset.mpr (disjoint_evenResidueSet_oddResidueSet n)
  have hEO_union : E ∪ O = Finset.univ := by
    ext x
    simp only [E, O, Finset.mem_union, Set.mem_toFinset, mem_evenResidueSet, mem_oddResidueSet,
      Finset.mem_univ, iff_true]; omega
  let A : Finset (ZMod n) := s ∩ E
  let B : Finset (ZMod n) := s ∩ O
  have hs_union : A ∪ B = s := by
    rw [← Finset.inter_union_distrib_left, hEO_union, Finset.inter_univ]
  have hAB_disj : Disjoint A B :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hEO_disj
  have hAB_card : A.card + B.card = n / 2 := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hs_union, hs_card]
  let B' : Finset (ZMod n) := O \ B
  have hB'_card : B'.card = A.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : B ⊆ O)
    change B'.card + B.card = O.card at h1; omega
  let d : ℕ := Fintype.card (ZMod n)ˣ
  let N : ZMod n → Finset (ZMod n) := fun x ↦ Finset.univ.filter (G.Adj x)
  have hN_card : ∀ x : ZMod n, (N x).card = d := fun x ↦ by
    have hn1 : n ≠ 1 := by omega
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun y ↦ y.2.2.unit
        invFun := fun u ↦ ⟨x - u, by
          simp only [G, SimpleGraph.unitaryCayleyGraph_adj_of_ne_one hn1, sub_sub_cancel]
          exact u.isUnit⟩
        left_inv := fun y ↦ Subtype.ext (by dsimp only; rw [IsUnit.unit_spec, sub_sub_cancel])
        right_inv := fun u ↦ Units.ext (by dsimp only; rw [IsUnit.unit_spec, sub_sub_cancel]) }
  have hN_A_sub : ∀ a ∈ A, N a ⊆ B' := fun a ha v hv ↦ by
    have hadj : G.Adj a v := (Finset.mem_filter.mp hv).2
    have ha_s : a ∈ S := Set.mem_toFinset.mp (Finset.mem_inter.mp ha).1
    have ha_E : a.val % 2 = 0 :=
      mem_evenResidueSet.mp (Set.mem_toFinset.mp (Finset.mem_inter.mp ha).2)
    have hv_odd : v.val % 2 = 1 := by
      have hne := mod_two_ne_of_adj_unitaryCayleyGraph hn hdvd hadj; omega
    exact Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hv_odd, fun hvB ↦
      hS ha_s (Set.mem_toFinset.mp (Finset.mem_inter.mp hvB).1) hadj.ne hadj⟩
  have hsum_A : (∑ a ∈ A, (B'.filter (G.Adj a)).card) = A.card * d := by
    have hcongr : ∀ a ∈ A, (B'.filter (G.Adj a)).card = d := fun a ha ↦ by
      have heq : B'.filter (G.Adj a) = N a := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, N]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hN_A_sub a ha (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩),
          h⟩⟩
      rw [heq, hN_card a]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hsum_comm :
      (∑ a ∈ A, (B'.filter (G.Adj a)).card) = ∑ v ∈ B', (A.filter (G.Adj v)).card := by
    calc
      (∑ a ∈ A, (B'.filter (G.Adj a)).card)
        = ∑ a ∈ A, ∑ v ∈ B', if G.Adj a v then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ v ∈ B', ∑ a ∈ A, if G.Adj a v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ B', ∑ a ∈ A, if G.Adj v a then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [G.adj_comm]
      _ = ∑ v ∈ B', (A.filter (G.Adj v)).card :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  have hle_B' : ∀ v ∈ B', (A.filter (G.Adj v)).card ≤ d := fun v _ ↦
    (Finset.card_le_card fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩).trans_eq (hN_card v)
  have heq_B' : ∀ v ∈ B', (A.filter (G.Adj v)).card = d := by
    have hsum_eq : (∑ v ∈ B', (A.filter (G.Adj v)).card) = ∑ _v ∈ B', d := by
      rw [← hsum_comm, hsum_A, ← hB'_card, Finset.sum_const, smul_eq_mul]
    exact (Finset.sum_eq_sum_iff_of_le hle_B').mp hsum_eq
  have hN_B'_sub : ∀ v ∈ B', N v ⊆ A := fun v hv ↦ by
    have hsub : A.filter (G.Adj v) ⊆ N v := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    have heq_set : A.filter (G.Adj v) = N v :=
      Finset.eq_of_subset_of_card_le hsub ((hN_card v).trans (heq_B' v hv).symm).le
    exact heq_set ▸ Finset.filter_subset _ _
  let C : Finset (ZMod n) := A ∪ B'
  have hC_closed : ∀ {u w : ZMod n}, u ∈ C → G.Adj u w → w ∈ C := fun {u w} hu hadj ↦ by
    have hwN : w ∈ N u := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩
    exact (Finset.mem_union.mp hu).elim
      (fun huA ↦ Finset.mem_union_right A (hN_A_sub u huA hwN))
      (fun huB' ↦ Finset.mem_union_left B' (hN_B'_sub u huB' hwN))
  have hC_walk : ∀ {u w : ZMod n}, G.Walk u w → u ∈ C → w ∈ C := by
    intro u w walk; induction walk with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (hC_closed hu hadj)
  rcases C.eq_empty_or_nonempty with hC_empty | ⟨u₀, hu₀⟩
  · right
    have hA_empty : A = ∅ := (Finset.union_eq_empty.mp hC_empty).1
    have hB_card : B.card = O.card := by
      rw [hA_empty, Finset.card_empty, zero_add] at hAB_card; omega
    have hB_eq_O : B = O := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hB_card.ge
    have hs_eq_O : s = O := by rw [← hs_union, hA_empty, Finset.empty_union, hB_eq_O]
    exact Set.toFinset_inj.mp hs_eq_O
  · left
    have hconn := unitaryCayleyGraph_connected n
    have hC_univ : C = Finset.univ := by
      ext w; simp only [Finset.mem_univ, iff_true]
      obtain ⟨walk⟩ := hconn u₀ w; exact hC_walk walk hu₀
    have hA_eq_E : A = E := by
      refine Finset.Subset.antisymm Finset.inter_subset_right fun x hxE ↦ ?_
      rcases Finset.mem_union.mp (hC_univ ▸ Finset.mem_univ x) with hxA | hxB'
      · exact hxA
      · exact False.elim (Finset.disjoint_left.mp hEO_disj hxE (Finset.mem_sdiff.mp hxB').1)
    have hs_eq_E : s = E := (Finset.eq_of_subset_of_card_le
      (hA_eq_E ▸ Finset.inter_subset_left : E ⊆ s) (hE_card.trans hs_card.symm).ge).symm
    exact Set.toFinset_inj.mp hs_eq_E

/-- Repaired even composite formula: for $n = \prod_{i=0}^{t-1} p_i^{r_i}$ with $t > 1$, $p_0 = 2$,
$p_0 < \dots < p_{t-1}$, and $0 < r_i$, the packing chromatic number of $G_{\mathbb{Z}_n}$ equals
$p_0^{r_0 - 1} (\prod_{i \ne 0} p_i^{r_i}) (p_0 - 1) + 1$ ($= n / 2 + 1$). -/
theorem packingChromaticNumber_unitaryCayleyGraph_even_composite {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 1 < t) (hp : ∀ i, (p i).Prime) (hp0 : p ⟨0, by omega⟩ = 2) (hmono : StrictMono p)
    (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph n) =
      p ⟨0, by omega⟩ ^ (r ⟨0, by omega⟩ - 1) *
        (∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, p i ^ r i) *
        (p ⟨0, by omega⟩ - 1) + 1 := by
  have ht_pos : 0 < t := by omega
  have hn6 : 6 ≤ n := six_le_of_even_composite_factorization ht hp hp0 hmono hr hn
  have hdvd2 : 2 ∣ n := two_dvd_of_even_composite ht hp0 hr hn
  have h2half : 2 * (n / 2) = n := Nat.mul_div_cancel' hdvd2
  have : NeZero n := ⟨by omega⟩
  let G := SimpleGraph.unitaryCayleyGraph n
  have hindep_half : G.indepNum = n / 2 := by
    rw [indepNum_unitaryCayleyGraph (by omega), minFac_eq_of_factorization ht_pos hp hmono hr hn,
      hp0]
  have hrhs :
      p ⟨0, by omega⟩ ^ (r ⟨0, by omega⟩ - 1) *
          (∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, p i ^ r i) * (p ⟨0, by omega⟩ - 1) + 1 =
        n - n / 2 + 1 := by
    rw [← factorization_sub_indep_eq ht_pos hr hn,
      ← indepNum_unitaryCayleyGraph_of_factorization ht_pos hp hmono hr hn, hindep_half]
  rw [hrhs]
  refine le_antisymm ?_ ?_
  · have hub := packingChromaticNumber_le_card_sub_indepNum_add_one G
    rwa [ZMod.card, hindep_half] at hub
  · let k := packingChromaticNumber G
    change n - n / 2 + 1 ≤ k
    obtain ⟨P⟩ := admitsPackingPartition_packingChromaticNumber G
    have hk_pos : 0 < k := P.pos_of_nonempty
    by_contra! hlt
    have hk2 : 2 ≤ k := by
      by_contra! hk1
      obtain ⟨P1⟩ : AdmitsPackingPartition G 1 := (by omega : k = 1) ▸ ⟨P⟩
      have hsum1 := P1.sum_ncard_parts
      rw [Fin.sum_univ_one, Nat.card_zmod] at hsum1
      have hle1 := (P1.isIPacking 0).ncard_le_indepNum (Nat.succ_pos 0)
      rw [hsum1, hindep_half] at hle1; omega
    obtain ⟨m, hkm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    obtain ⟨Q⟩ : AdmitsPackingPartition G (m + 2) := hkm ▸ ⟨P⟩
    have hQ0_le : (Q.parts 0).ncard ≤ n / 2 :=
      hindep_half ▸ (Q.isIPacking 0).ncard_le_indepNum (Nat.succ_pos 0)
    have hQ1_le : (Q.parts 1).ncard ≤ 2 :=
      ncard_le_two_of_isIPacking_two_even_composite ht hp hp0 hmono hr hn (Q.isIPacking 1)
    have hQ01_le : (Q.parts 0).ncard + (Q.parts 1).ncard ≤ n / 2 + 1 := by
      rcases lt_or_eq_of_le hQ0_le with hlt0 | heq0
      · omega
      · have hrig := eq_evenResidueSet_or_eq_oddResidueSet_of_isIndepSet_ncard_eq_half
          (by omega) hdvd2 (isIPacking_one_iff.mp (Q.isIPacking 0)) heq0
        have hdisj01 : Disjoint (Q.parts 1) (Q.parts 0) :=
          Q.pairwiseDisjoint (fun h ↦ by have hv := congrArg Fin.val h; simp at hv)
        have hsame_par : ∀ u ∈ Q.parts 1, ∀ v ∈ Q.parts 1, u.val % 2 = v.val % 2 := by
          intro u hu v hv
          have hu0 := Set.disjoint_left.mp hdisj01 hu
          have hv0 := Set.disjoint_left.mp hdisj01 hv
          rcases hrig with hE | hO
          · rw [hE, mem_evenResidueSet] at hu0 hv0; omega
          · rw [hO, mem_oddResidueSet] at hu0 hv0; omega
        have hsub1 : (Q.parts 1).Subsingleton := fun u hu v hv ↦ by
          by_contra hne
          have hed2 := edist_unitaryCayleyGraph_eq_two_of_mod_two_eq_even_composite
            ht hp hp0 hmono hr hn hne (hsame_par u hu v hv)
          have hge3 := (Q.isIPacking 1).edist_ge hu hv hne
          rw [Fin.val_one, hed2] at hge3; norm_cast at hge3
        have hQ1_le1 : (Q.parts 1).ncard ≤ 1 := (Set.ncard_le_one hsub1.finite).mpr hsub1
        omega
    have hQrest : ∀ j : Fin m, (Q.parts j.succ.succ).ncard ≤ 1 := fun j ↦
      ncard_le_one_of_isIPacking_three_le_even_composite ht hp hp0 hmono hr hn
        (by simp : 3 ≤ j.succ.succ.val + 1) (Q.isIPacking j.succ.succ)
    have hsum := Q.sum_ncard_parts
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.card_zmod] at hsum
    have htot_le : n ≤ (n / 2 + 1) + m := by
      calc
        n = ((Q.parts 0).ncard + (Q.parts 1).ncard) + ∑ j : Fin m, (Q.parts j.succ.succ).ncard :=
          hsum.symm.trans (add_assoc _ _ _).symm
        _ ≤ (n / 2 + 1) + ∑ _j : Fin m, 1 :=
          add_le_add hQ01_le (Finset.sum_le_sum fun j _ ↦ hQrest j)
        _ = (n / 2 + 1) + m := by simp
    omega

end EvenComposite

/-! ### 5. Unified Formulas for All $n \ge 2$ -/

section UnifiedFormulas

/-- Unified prime-factorization formula across all four regimes (prime, proper prime power, odd
composite, and even composite): for every $n = \prod_{i=0}^{t-1} p_i^{r_i}$ with $0 < t$,
$p_0 < \dots < p_{t-1}$, and $0 < r_i$,
$\chi_\rho(G_{\mathbb{Z}_n}) = p_0^{r_0 - 1} (\prod_{i \ne 0} p_i^{r_i}) (p_0 - 1) + 1$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_of_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph n) =
      p ⟨0, ht⟩ ^ (r ⟨0, ht⟩ - 1) *
        (∏ i ∈ Finset.univ.erase ⟨0, ht⟩, p i ^ r i) *
        (p ⟨0, ht⟩ - 1) + 1 := by
  by_cases ht1 : t = 1
  · subst ht1
    have herase : (Finset.univ : Finset (Fin 1)).erase ⟨0, ht⟩ = ∅ := by
      ext i; fin_cases i; simp
    have hn1 : n = p ⟨0, ht⟩ ^ r ⟨0, ht⟩ := by rw [hn, Fin.prod_univ_one]; rfl
    by_cases hr1 : r ⟨0, ht⟩ = 1
    · have hn_p : n = p ⟨0, ht⟩ := by rw [hn1, hr1, pow_one]
      rw [hn_p, packingChromaticNumber_unitaryCayleyGraph_of_prime (hp ⟨0, ht⟩), herase, hr1,
        Nat.sub_self, pow_zero, Finset.prod_empty, one_mul, one_mul]
      have hp2 : 2 ≤ p ⟨0, ht⟩ := (hp ⟨0, ht⟩).two_le; omega
    · have hr_gt : 1 < r ⟨0, ht⟩ := by have := hr ⟨0, ht⟩; omega
      rw [hn1, packingChromaticNumber_unitaryCayleyGraph_prime_pow (hp ⟨0, ht⟩) hr_gt]
      have hsub := factorization_sub_indep_eq ht hr hn
      rw [herase, Finset.prod_empty, mul_one] at hsub ⊢
      rw [← hsub, hn1]
  · have ht_gt : 1 < t := by omega
    have hp2 : 2 ≤ p ⟨0, ht⟩ := (hp ⟨0, ht⟩).two_le
    by_cases hp0 : p ⟨0, ht⟩ = 2
    · exact packingChromaticNumber_unitaryCayleyGraph_even_composite ht_gt hp hp0 hmono hr hn
    · exact packingChromaticNumber_unitaryCayleyGraph_odd_composite ht_gt hp (by omega) hmono hr hn

/-- Closed-form packing chromatic number of $G_{\mathbb{Z}_n}$ for every integer $n \ge 2$:
$\chi_\rho(G_{\mathbb{Z}_n}) = n - n / \mathrm{minFac}(n) + 1$. -/
theorem packingChromaticNumber_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph n) = n - n / n.minFac + 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  let t : ℕ := n.primeFactors.card
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn0⟩
  have ht : 0 < t := Finset.card_pos.mpr ⟨n.minFac, hmf_mem⟩
  let e : Fin t ↪o ℕ := n.primeFactors.orderEmbOfFin rfl
  let p : Fin t → ℕ := fun i ↦ e i
  let r : Fin t → ℕ := fun i ↦ n.factorization (p i)
  have hp_mem : ∀ i : Fin t, p i ∈ n.primeFactors := Finset.orderEmbOfFin_mem n.primeFactors rfl
  have hp : ∀ i : Fin t, (p i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hp_mem i)
  have hmono : StrictMono p := e.strictMono
  have hr : ∀ i : Fin t, 0 < r i := fun i ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem i))
  have hmap_eq : Finset.univ.map e.toEmbedding = n.primeFactors := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [t])
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩; exact hp_mem i
  have hn_prod : n = ∏ i : Fin t, p i ^ r i :=
    (Nat.prod_primeFactors_pow_factorization hn0).trans
      (by rw [← hmap_eq]; exact Finset.prod_map _ _ _)
  rw [packingChromaticNumber_unitaryCayleyGraph_of_factorization ht hp hmono hr hn_prod,
    ← factorization_sub_indep_eq ht hr hn_prod,
    ← indepNum_unitaryCayleyGraph_of_factorization ht hp hmono hr hn_prod,
    indepNum_unitaryCayleyGraph hn]

end UnifiedFormulas

/-! ### 6. Source Discrepancy Counterexample Witnesses -/

section ErrataWitnesses

/-- Explicit graph isomorphism $G_{\mathbb{Z}_6} \simeq_g C_6$ identifying residues in `ZMod 6`
with vertices of `SimpleGraph.cycleGraph 6`. -/
def unitaryCayleyGraphSixIsoCycleGraphSix :
    SimpleGraph.unitaryCayleyGraph 6 ≃g SimpleGraph.cycleGraph 6 where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val, x.val_lt⟩
      invFun := fun i ↦ (i.val : ZMod 6)
      left_inv := fun x ↦ ZMod.natCast_zmod_val x
      right_inv := fun i ↦ by ext; exact ZMod.val_natCast_of_lt i.isLt }
  map_rel_iff' := by
    have hrel : ∀ x y : ZMod 6,
        (SimpleGraph.cycleGraph 6).Adj ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩ ↔
          (SimpleGraph.unitaryCayleyGraph 6).Adj x y := by decide
    exact fun x y ↦ hrel x y

@[simp, grind =]
theorem unitaryCayleyGraphSixIsoCycleGraphSix_val (x : ZMod 6) :
    (unitaryCayleyGraphSixIsoCycleGraphSix x).val = x.val := rfl

/-- Exact packing chromatic number of $G_{\mathbb{Z}_6}$: $\chi_\rho(G_{\mathbb{Z}_6}) = 4$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_six :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph 6) = 4 := by
  rw [packingChromaticNumber_unitaryCayleyGraph (by decide)]; decide

/-- Exact packing chromatic number of the $6$-cycle $C_6$: $\chi_\rho(C_6) = 4$. -/
theorem packingChromaticNumber_cycleGraph_six :
    packingChromaticNumber (SimpleGraph.cycleGraph 6) = 4 :=
  (packingChromaticNumber_congr unitaryCayleyGraphSixIsoCycleGraphSix).symm.trans
    packingChromaticNumber_unitaryCayleyGraph_six

/-- Concrete counterexample on $n = 6 = 2^1 \cdot 3^1$ (`p = ![2, 3]`, `r = ![1, 1]`) showing that
every hypothesis of the even-composite regime is satisfied while
$\chi_\rho(G_{\mathbb{Z}_6}) = 4 \ne 3 = p_0^{r_0 - 1} p_1^{r_1} (p_0 - 1)$. -/
theorem even_composite_six_counterexample :
    ∃ p r : Fin 2 → ℕ,
      p = ![2, 3] ∧ r = ![1, 1] ∧ (∀ i, (p i).Prime) ∧ p 0 = 2 ∧ StrictMono p ∧ (∀ i, 0 < r i) ∧
        (6 = ∏ i, p i ^ r i) ∧
        packingChromaticNumber (SimpleGraph.unitaryCayleyGraph 6) ≠
          p 0 ^ (r 0 - 1) * (∏ i ∈ Finset.univ.erase 0, p i ^ r i) * (p 0 - 1) := by
  refine ⟨![2, 3], ![1, 1], rfl, rfl, fun i ↦ by fin_cases i <;> decide, rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    fun i ↦ by fin_cases i <;> decide, by decide, ?_⟩
  rw [packingChromaticNumber_unitaryCayleyGraph_six]; decide

/-- For every even composite modulus $n = \prod_{i=0}^{t-1} p_i^{r_i}$ ($t > 1$, $p_0 = 2$,
$p_0 < \dots < p_{t-1}$, $0 < r_i$), the packing chromatic number of $G_{\mathbb{Z}_n}$ is strictly
not equal to the unrepaired expression $p_0^{r_0 - 1} (\prod_{i \ne 0} p_i^{r_i}) (p_0 - 1)$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_ne_unrepaired_even_composite
    {t n : ℕ} {p r : Fin t → ℕ} (ht : 1 < t) (hp : ∀ i, (p i).Prime)
    (hp0 : p ⟨0, by omega⟩ = 2) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph n) ≠
      p ⟨0, by omega⟩ ^ (r ⟨0, by omega⟩ - 1) *
        (∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, p i ^ r i) * (p ⟨0, by omega⟩ - 1) := by
  rw [packingChromaticNumber_unitaryCayleyGraph_even_composite ht hp hp0 hmono hr hn]
  exact Nat.succ_ne_self _

/-- Concrete counterexample on $n = 15 = 3^1 \cdot 5^1$ (`p = ![3, 5]`, `r = ![1, 1]`): the fiber
$S = \{x \in \mathbb{Z}_{15} \mid x \equiv 0 \pmod{5}\}$ is an independent set in
$G_{\mathbb{Z}_{15}}$ whose first-coordinate projection to $\mathbb{Z}_3$ under the Chinese
Remainder isomorphism has cardinality $3 > 1 = 3^{1 - 1}$. -/
theorem odd_composite_fifteen_first_coord_indepSet_counterexample :
    ∃ (p r : Fin 2 → ℕ) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
      (hn : 15 = ∏ i, p i ^ r i) (S : Set (ZMod 15)),
      p = ![3, 5] ∧ r = ![1, 1] ∧ 3 ≤ p 0 ∧ (∀ i, 0 < r i) ∧
        (SimpleGraph.unitaryCayleyGraph 15).IsIndepSet S ∧
        ((fun x ↦ zmodFactorizationRingEquiv hp hmono hn x 0) '' S).ncard = 3 ∧
        p 0 ^ (r 0 - 1) <
          ((fun x ↦ zmodFactorizationRingEquiv hp hmono hn x 0) '' S).ncard := by
  let p : Fin 2 → ℕ := ![3, 5]
  let r : Fin 2 → ℕ := ![1, 1]
  have hp : ∀ i : Fin 2, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hmono : StrictMono p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have hr : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> decide
  have hn : 15 = ∏ i : Fin 2, p i ^ r i := by decide
  let e := zmodFactorizationRingEquiv hp hmono hn
  let S : Set (ZMod 15) := {x : ZMod 15 | e x 1 = 0}
  have hS_ind : (SimpleGraph.unitaryCayleyGraph 15).IsIndepSet S := by
    have : Nontrivial (ZMod (p 1 ^ r 1)) := ZMod.nontrivial_of_two_le (by decide)
    intro x hx y hy _ hadj
    let π₁ : ZMod 15 →+* ZMod (p 1 ^ r 1) :=
      (Pi.evalRingHom (fun i : Fin 2 ↦ ZMod (p i ^ r i)) 1).comp e.toRingHom
    have hu : IsUnit (π₁ (x - y)) := hadj.2.map π₁
    have hx0 : π₁ x = 0 := hx
    have hy0 : π₁ y = 0 := hy
    rw [map_sub, hx0, hy0, sub_self] at hu; exact not_isUnit_zero hu
  have himg_univ : ((fun x ↦ e x 0) '' S) = Set.univ := by
    ext a; simp only [Set.mem_image, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
    refine ⟨e.symm (Function.update 0 0 a), ?_, ?_⟩ <;> simp [e.apply_symm_apply]
  have himg_card : ((fun x ↦ e x 0) '' S).ncard = 3 := by
    have : NeZero (p 0 ^ r 0) := ⟨by decide⟩
    rw [himg_univ, Set.ncard_univ, Nat.card_zmod]; decide
  refine ⟨p, r, hp, hmono, hn, S, rfl, rfl, by decide, hr, hS_ind, himg_card, ?_⟩
  rw [himg_card]; decide

end ErrataWitnesses

/-! ### 7. Exact Benchmark Evaluations for Unitary Cayley Graphs -/

section TableTwoBenchmarks

/-- Exact packing chromatic number of $G_{\mathbb{Z}_5}$: $\chi_\rho(G_{\mathbb{Z}_5}) = 5$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_five :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph 5) = 5 :=
  packingChromaticNumber_unitaryCayleyGraph_of_prime Nat.prime_five

/-- Exact packing chromatic number of $G_{\mathbb{Z}_{16}}$:
$\chi_\rho(G_{\mathbb{Z}_{16}}) = 9$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_sixteen :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph 16) = 9 := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl,
    packingChromaticNumber_unitaryCayleyGraph_prime_pow Nat.prime_two (by decide)]; decide

/-- Exact packing chromatic number of $G_{\mathbb{Z}_{21}}$:
$\chi_\rho(G_{\mathbb{Z}_{21}}) = 15$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_twentyOne :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph 21) = 15 := by
  rw [packingChromaticNumber_unitaryCayleyGraph_odd_composite (t := 2) (p := ![3, 7])
    (r := ![1, 1]) (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (fun i ↦ by fin_cases i <;> decide) (by decide)]; decide

/-- Exact packing chromatic number of $G_{\mathbb{Z}_{27}}$:
$\chi_\rho(G_{\mathbb{Z}_{27}}) = 19$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_twentySeven :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph 27) = 19 := by
  rw [show (27 : ℕ) = 3 ^ 3 from rfl,
    packingChromaticNumber_unitaryCayleyGraph_prime_pow Nat.prime_three (by decide)]; decide

/-- Exact packing chromatic number of $G_{\mathbb{Z}_{45}}$:
$\chi_\rho(G_{\mathbb{Z}_{45}}) = 31$. -/
theorem packingChromaticNumber_unitaryCayleyGraph_fortyFive :
    packingChromaticNumber (SimpleGraph.unitaryCayleyGraph 45) = 31 := by
  rw [packingChromaticNumber_unitaryCayleyGraph_odd_composite (t := 2) (p := ![3, 5])
    (r := ![2, 1]) (by decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (fun i ↦ by fin_cases i <;> decide) (by decide)]; decide

end TableTwoBenchmarks

end Papers.arxiv_2505_06099
