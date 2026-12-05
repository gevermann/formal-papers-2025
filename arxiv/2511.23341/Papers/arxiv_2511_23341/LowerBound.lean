module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_23341.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-!
# Section 3 Lower Bound for Hypergraph Universality (`arXiv:2511.23341`)

This module formalizes Section 3 (`main.tex:122-124, 184-209`) of Allen, Böttcher, and Katz,
*Bounds for Hypergraph Universality* (`arXiv:2511.23341`), using only standard Lean axioms:

- `connectedBoundedDegenerateSet`: the family of connected `r`-uniform hypergraphs on `Fin n`
  with standard `D`-degeneracy ordering and maximum degree at most `r * D + 1`.
- `thm_lower_bd_nonvacuous`: joint non-vacuity witness exhibiting a connected nonempty-edge member
  of `BoundedDegDegenerateClass r n D (r * D + 1)` and universality of `complete r (Fin n)`.
- `eq_lower_bd_s_false`: disproof of the literal intermediate counting inequality (`eq:lower_bd_s`,
  `main.tex:195-197`) for all `r ≥ 7` and `D = 1`.
- `thm_lower_bd_two`: literal Theorem 1.2 lower bound `(1 / (100 * 2^2 * D)) * n^(2 - 1 / D)`
  for `r = 2` and all `D ≥ 1`.
- `thm_lower_bd_repaired`: repaired general lower bound
  `(1 / (100 * (r^2 * D)^r)) * n^(r - 1 / D)` for all `r ≥ 2` and `D ≥ 1`.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset Filter
open scoped Topology

/-! ### Connected bounded-degree degenerate hypergraphs -/

/-- The finite set of all `r`-uniform hypergraphs on `Fin n`. -/
def allUniformHypergraphs (r n : ℕ) :
    Finset (TauCeti.UniformHypergraph r (Fin n)) :=
  (((univ : Finset (Fin n)).powersetCard r).powerset).attach.map
    ⟨fun E => ⟨E.1, fun _ he => (mem_powersetCard.mp (mem_powerset.mp E.2 he)).2⟩,
      fun _ _ h => Subtype.ext (congrArg TauCeti.UniformHypergraph.edges h)⟩

private lemma mem_allUniformHypergraphs {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    H ∈ allUniformHypergraphs r n := by
  rw [allUniformHypergraphs, Finset.mem_map]
  exact ⟨⟨H.edges, mem_powerset.mpr H.edges_subset_powersetCard⟩, mem_attach _ _,
    TauCeti.UniformHypergraph.ext rfl⟩

/-- The finite set of connected `r`-uniform hypergraphs on `Fin n` for which the standard vertex
ordering is a `D`-degeneracy ordering and every vertex has degree at most `r * D + 1`. -/
noncomputable def connectedBoundedDegenerateSet (r n D : ℕ) :
    Finset (TauCeti.UniformHypergraph r (Fin n)) :=
  @Finset.filter _
    (fun H => H.IsConnected ∧ IsDegenerateOrdering H D (Equiv.refl (Fin n)) ∧
      ∀ v : Fin n, H.degree v ≤ r * D + 1)
    (Classical.decPred _) (allUniformHypergraphs r n)

/-- Definitional unfolding of `connectedBoundedDegenerateSet`. -/
lemma connectedBoundedDegenerateSet_def (r n D : ℕ) :
    connectedBoundedDegenerateSet r n D =
      @Finset.filter _
        (fun H => H.IsConnected ∧ IsDegenerateOrdering H D (Equiv.refl (Fin n)) ∧
          ∀ v : Fin n, H.degree v ≤ r * D + 1)
        (Classical.decPred _) (allUniformHypergraphs r n) := by
  rfl

/-- Membership characterization of `connectedBoundedDegenerateSet`. -/
@[simp]
lemma mem_connectedBoundedDegenerateSet_iff {r n D : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} :
    H ∈ connectedBoundedDegenerateSet r n D ↔
      H.IsConnected ∧ IsDegenerateOrdering H D (Equiv.refl (Fin n)) ∧
        ∀ v : Fin n, H.degree v ≤ r * D + 1 := by
  rw [connectedBoundedDegenerateSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (mem_allUniformHypergraphs H)

private lemma mem_boundedDegDegenerateClass_of_mem {r n D : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} (hH : H ∈ connectedBoundedDegenerateSet r n D) :
    H ∈ BoundedDegDegenerateClass r n D (r * D + 1) := by
  rcases mem_connectedBoundedDegenerateSet_iff.mp hH with ⟨_, hord, hdeg⟩
  exact mem_boundedDegDegenerateClass_iff.mpr ⟨isDegenerate_of_isDegenerateOrdering hord, hdeg⟩

/-! ### Elementary combinatorial and analytic inequalities -/

private lemma choose_le_choose_of_le_half {N q k : ℕ} (hqk : q ≤ k) (hkN : 2 * k ≤ N) :
    N.choose q ≤ N.choose k := by
  induction k, hqk using Nat.le_induction with
  | base => exact le_rfl
  | succ j hqj ih =>
    have hmul : N.choose j * (j + 1) ≤ N.choose (j + 1) * (j + 1) := by
      have hsucc := Nat.choose_succ_right_eq N j
      have hle : N.choose j * (j + 1) ≤ N.choose j * (N - j) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    exact (ih (by omega)).trans (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j))

private lemma card_le_factorial_of_inj_equiv {α β : Type*} [Fintype β] {n : ℕ}
    {S : Finset α} (hβ : Fintype.card β = n)
    (f : ∀ x, x ∈ S → Fin n ≃ β)
    (hf : ∀ x hx y hy, f x hx = f y hy → x = y) : S.card ≤ n.factorial := by
  classical
  calc
    S.card = (S.attach.image fun p : {x // x ∈ S} => f p.1 p.2).card := by
      rw [card_image_of_injOn, card_attach]
      intro p₁ _ p₂ _ hEq
      exact Subtype.ext (hf p₁.1 p₁.2 p₂.1 p₂.2 hEq)
    _ ≤ Fintype.card (Fin n ≃ β) := card_le_univ _
    _ = n.factorial := by
      have heq : Fin n ≃ β := Fintype.equivOfCardEq (by simp [hβ])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) heq.symm),
        Fintype.card_perm, Fintype.card_fin]

private lemma card_filter_le_mul_ge {k M S : ℕ} (deg : Fin k → ℕ)
    (hsum : ∑ v : Fin k, deg v ≤ S) :
    k * (M + 1) ≤ ((univ : Finset (Fin k)).filter fun v => deg v ≤ M).card * (M + 1) + S := by
  let avail := (univ : Finset (Fin k)).filter fun v => deg v ≤ M
  let high := (univ : Finset (Fin k)).filter fun v => M + 1 ≤ deg v
  have hdisj : Disjoint avail high := disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : avail ∪ high = univ := by
    ext v; simp only [avail, high, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hcard : avail.card + high.card = k := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hhigh : high.card * (M + 1) ≤ S :=
    calc
      high.card * (M + 1) = ∑ _v ∈ high, (M + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ high, deg v := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ ∑ v : Fin k, deg v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ S := hsum
  change k * (M + 1) ≤ avail.card * (M + 1) + S
  nlinarith

private lemma pow_div_exp_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hexp : ((n : ℝ) ^ n) / (n.factorial : ℝ) ≤ Real.exp 1 ^ n := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hexp
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]
  linarith

private lemma factorial_le_exp_mul_self_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : (j : ℝ) / ((j : ℝ) + 1) ≤ Real.exp (-(1 / ((j : ℝ) + 1))) := by
      have hadd := Real.add_one_le_exp (-(1 / ((j : ℝ) + 1)))
      rwa [show -(1 / ((j : ℝ) + 1)) + 1 = (j : ℝ) / ((j : ℝ) + 1) by field_simp; ring] at hadd
    have h2 : Real.exp (1 / ((j : ℝ) + 1)) ≤ ((j : ℝ) + 1) / (j : ℝ) := by
      rw [Real.exp_neg] at h1
      simpa [inv_inv, inv_div] using inv_anti₀ (div_pos hj_pos hj1_pos) h1
    have hstep : Real.exp 1 ≤ (((j : ℝ) + 1) / (j : ℝ)) ^ (j + 1) := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 (j + 1)
      rw [← Real.exp_nat_mul] at hpow
      rwa [show ((j + 1 : ℕ) : ℝ) * (1 / ((j : ℝ) + 1)) = 1 by push_cast; field_simp] at hpow
    have hkey : (j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j ≤
        (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1) := by
      rw [div_pow, le_div_iff₀ (pow_pos hj_pos (j + 1))] at hstep
      rw [div_pow, div_pow, le_div_iff₀ (pow_pos (Real.exp_pos 1) (j + 1))]
      have heq : (j : ℝ) * ((j : ℝ) ^ j / Real.exp 1 ^ j) * Real.exp 1 ^ (j + 1) =
          Real.exp 1 * (j : ℝ) ^ (j + 1) := by
        rw [pow_succ, pow_succ]; field_simp [(Real.exp_pos 1).ne']
      linarith
    rw [Nat.factorial_succ]; push_cast
    calc
      ((j : ℝ) + 1) * (j.factorial : ℝ)
          ≤ ((j : ℝ) + 1) * (Real.exp 1 * (j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j) :=
        mul_le_mul_of_nonneg_left ih hj1_pos.le
      _ = Real.exp 1 * ((j : ℝ) + 1) * ((j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j) := by ring
      _ ≤ Real.exp 1 * ((j : ℝ) + 1) * (((j : ℝ) + 1) / Real.exp 1) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)

private lemma factorial_gt_30_mul_sq {r : ℕ} (hr : 7 ≤ r) : 30 * r ^ 2 < r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h1 : 30 * (k + 1) ^ 2 ≤ (k + 1) * (30 * k ^ 2) := by nlinarith
    have h2 : (k + 1) * (30 * k ^ 2) < (k + 1) * k.factorial :=
      Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos k)
    omega

/-! ### Disproof of the literal intermediate counting inequality for `r ≥ 7, D = 1` -/

/-- Disproof of the literal intermediate lower bound on the family size for all `r ≥ 7` and
`D = 1`: the total number of `n`-edge `r`-uniform hypergraphs on `Fin n` is strictly smaller than
`10^{-n} (r * 1)^{-2n} n^{(r - 1) n}` for all sufficiently large `n`. -/
theorem eq_lower_bd_s_false {r : ℕ} (hr : 7 ≤ r) :
    ∀ᶠ n : ℕ in atTop,
      ((connectedBoundedDegenerateSet r n 1).card : ℝ) <
        (10 : ℝ) ^ (-(n : ℤ)) * ((r : ℝ) * 1) ^ (-(2 * (n : ℤ))) *
          (n : ℝ) ^ ((r - 1) * n) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_gt : (30 : ℝ) * (r : ℝ) ^ 2 < (r.factorial : ℝ) := by
    exact_mod_cast factorial_gt_30_mul_sq hr
  let c : ℝ := Real.exp 1 * (10 * (r : ℝ) ^ 2) / (r.factorial : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos r))]
    nlinarith [Real.exp_one_lt_d9]
  have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * c ^ n) atTop (nhds 0) := by
    simpa [add_mul] using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hc_pos.le hc_lt).add
      (tendsto_pow_const_mul_const_pow_of_lt_one 0 hc_pos.le hc_lt)
  filter_upwards [htend.eventually (gt_mem_nhds one_pos), eventually_ge_atTop (2 * r ^ 2)] with
    n hn_small hn_r2
  have hn_pos : 1 ≤ n := by nlinarith
  have h2n_le : 2 * n ≤ n.choose r := by
    have hlb := choose_lower_bound (by omega : 1 ≤ r) (by nlinarith : r ≤ n)
    have hdiv : (2 : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]; exact_mod_cast (by nlinarith : 2 * r ≤ n)
    have hpow2 : ((n : ℝ) / (r : ℝ)) ^ 2 ≤ ((n : ℝ) / (r : ℝ)) ^ r :=
      pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ r)
    have h2n : (2 : ℝ) * (n : ℝ) ≤ ((n : ℝ) / (r : ℝ)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hr_pos 2)]
      have : (2 : ℝ) * (r : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn_r2
      nlinarith
    exact_mod_cast h2n.trans (hpow2.trans hlb)
  have hcard_le : (connectedBoundedDegenerateSet r n 1).card ≤ (n + 1) * (n.choose r).choose n := by
    let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard r
    have hsub : (connectedBoundedDegenerateSet r n 1).image (fun H => H.edges) ⊆
        (range (n + 1)).biUnion (fun q => U.powersetCard q) := by
      intro E hE
      rcases mem_image.mp hE with ⟨H, hH, rfl⟩
      have hedges : H.edges.card ≤ n := by
        simpa using card_edges_le_of_isDegenerateOrdering (by omega : 1 ≤ r)
          (mem_connectedBoundedDegenerateSet_iff.mp hH).2.1
      exact mem_biUnion.mpr ⟨H.edges.card, mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨H.edges_subset_powersetCard, rfl⟩⟩
    calc
      (connectedBoundedDegenerateSet r n 1).card
          = ((connectedBoundedDegenerateSet r n 1).image (fun H => H.edges)).card :=
        (card_image_of_injOn fun _ _ _ _ h => TauCeti.UniformHypergraph.ext h).symm
      _ ≤ ∑ q ∈ range (n + 1), (U.powersetCard q).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _q ∈ range (n + 1), (n.choose r).choose n :=
        sum_le_sum fun q hq => by
          simpa [U, card_powersetCard] using
            choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (mem_range.mp hq)) h2n_le
      _ = (n + 1) * (n.choose r).choose n := by simp
  have hbase_le : Real.exp 1 * (n.choose r : ℝ) / (n : ℝ) ≤
      (Real.exp 1 / (r.factorial : ℝ)) * (n : ℝ) ^ (r - 1) := by
    have hch : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
      have hdesc : n.choose r * r.factorial = n.descFactorial r := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast hdesc ▸ Nat.descFactorial_le_pow n r
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hch (Real.exp_pos 1).le) (Nat.cast_nonneg n)
    refine h1.trans_eq ?_
    have hn_r : (n : ℝ) ^ r = (n : ℝ) ^ (r - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hn_r]; field_simp [hn_ne]
  have hupper : ((connectedBoundedDegenerateSet r n 1).card : ℝ) ≤
      ((n : ℝ) + 1) * (Real.exp 1 / (r.factorial : ℝ)) ^ n * (n : ℝ) ^ ((r - 1) * n) := by
    have hcast : ((connectedBoundedDegenerateSet r n 1).card : ℝ) ≤
        ((n : ℝ) + 1) * ((n.choose r).choose n : ℝ) := by exact_mod_cast hcard_le
    have hpow : ((n.choose r).choose n : ℝ) ≤
        (Real.exp 1 / (r.factorial : ℝ)) ^ n * (n : ℝ) ^ ((r - 1) * n) := by
      simpa [mul_pow, ← pow_mul] using
        (choose_upper_bound (n := n.choose r) hn_pos).trans
          (pow_le_pow_left₀ (by positivity) hbase_le n)
    calc
      ((connectedBoundedDegenerateSet r n 1).card : ℝ)
          ≤ ((n : ℝ) + 1) * ((n.choose r).choose n : ℝ) := hcast
      _ ≤ ((n : ℝ) + 1) * ((Real.exp 1 / (r.factorial : ℝ)) ^ n * (n : ℝ) ^ ((r - 1) * n)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((n : ℝ) + 1) * (Real.exp 1 / (r.factorial : ℝ)) ^ n * (n : ℝ) ^ ((r - 1) * n) := by ring
  have hrhs_eq :
      (10 : ℝ) ^ (-(n : ℤ)) * ((r : ℝ) * 1) ^ (-(2 * (n : ℤ))) * (n : ℝ) ^ ((r - 1) * n) =
        (1 / (10 * (r : ℝ) ^ 2)) ^ n * (n : ℝ) ^ ((r - 1) * n) := by
    rw [mul_one, zpow_neg, zpow_natCast, zpow_neg,
      show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul, div_pow, one_pow, mul_pow]
    ring
  rw [hrhs_eq]
  have hfac_eq : Real.exp 1 / (r.factorial : ℝ) = c * (1 / (10 * (r : ℝ) ^ 2)) := by
    dsimp [c]; field_simp [hr_pos.ne']
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  calc
    ((connectedBoundedDegenerateSet r n 1).card : ℝ)
        ≤ (((n : ℝ) + 1) * c ^ n) * ((1 / (10 * (r : ℝ) ^ 2)) ^ n * (n : ℝ) ^ ((r - 1) * n)) := by
      simpa [hfac_eq, mul_pow, mul_assoc] using hupper
    _ < 1 * ((1 / (10 * (r : ℝ) ^ 2)) ^ n * (n : ℝ) ^ ((r - 1) * n)) :=
      mul_lt_mul_of_pos_right hn_small (by positivity)
    _ = (1 / (10 * (r : ℝ) ^ 2)) ^ n * (n : ℝ) ^ ((r - 1) * n) := one_mul _

/-! ### Upper bound on the family size from universality -/

private lemma exists_edge_mem_of_isConnected {r n : ℕ} (hn : 2 ≤ n)
    {H : TauCeti.UniformHypergraph r (Fin n)} (hconn : H.IsConnected) (v : Fin n) :
    ∃ e ∈ H.edges, v ∈ e := by
  rw [isConnected_iff_reflTransGen] at hconn
  have hw : ∃ w : Fin n, v ≠ w := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  rcases hw with ⟨w, hvw⟩
  rcases Relation.ReflTransGen.cases_head (hconn.2 v w) with rfl | ⟨_, ⟨e, he, hve, _⟩, _⟩
  · exact absurd rfl hvw
  · exact ⟨e, he, hve⟩

private lemma card_connectedBoundedDegenerateSet_le_of_universal {r D n : ℕ}
    {V : Type*} [DecidableEq V] (hr : 2 ≤ r) (hn : r ≤ n)
    {Γ : TauCeti.UniformHypergraph r V}
    (huniv : IsUniversalFor (BoundedDegDegenerateClass r n D (r * D + 1)) Γ) :
    (connectedBoundedDegenerateSet r n D).card ≤
      (∑ q ∈ Icc 1 (D * n), (Γ.edges.card).choose q) * n.factorial := by
  classical
  have huniv' : ∀ H ∈ connectedBoundedDegenerateSet r n D, H.Embeds Γ := fun H hH => by
    rw [isUniversalFor_def] at huniv
    exact huniv H (mem_boundedDegDegenerateClass_of_mem hH)
  let S : Finset {H // H ∈ connectedBoundedDegenerateSet r n D} :=
    (connectedBoundedDegenerateSet r n D).attach
  let emb : {H // H ∈ connectedBoundedDegenerateSet r n D} → (Fin n → V) := fun p =>
    Classical.choose (TauCeti.UniformHypergraph.embeds_iff.mp (huniv' p.1 p.2))
  have hemb : ∀ p : {H // H ∈ connectedBoundedDegenerateSet r n D}, p.1.IsEmbed Γ (emb p) :=
    fun p => Classical.choose_spec (TauCeti.UniformHypergraph.embeds_iff.mp (huniv' p.1 p.2))
  let imgEdges : {H // H ∈ connectedBoundedDegenerateSet r n D} → Finset (Finset V) := fun p =>
    p.1.edges.image (fun e => e.image (emb p))
  let T : Finset (Finset (Finset V)) :=
    Γ.edges.powerset.filter fun E => 1 ≤ E.card ∧ E.card ≤ D * n ∧ (E.biUnion id).card = n
  have himg_biUnion : ∀ p, (imgEdges p).biUnion id = univ.image (emb p) := by
    intro p
    have hconn := (mem_connectedBoundedDegenerateSet_iff.mp p.2).1
    ext x
    simp only [imgEdges, mem_biUnion, id_eq]
    constructor
    · rintro ⟨s, hs, hxs⟩
      rcases mem_image.mp hs with ⟨e, _, rfl⟩
      rcases mem_image.mp hxs with ⟨u, _, rfl⟩
      exact mem_image_of_mem _ (mem_univ u)
    · intro hx
      rcases mem_image.mp hx with ⟨u, _, rfl⟩
      rcases exists_edge_mem_of_isConnected (by omega : 2 ≤ n) hconn u with ⟨e, he, hue⟩
      exact ⟨e.image (emb p), mem_image_of_mem _ he, mem_image_of_mem _ hue⟩
  have himg_mem : ∀ p ∈ S, imgEdges p ∈ T := by
    intro p _
    rcases mem_connectedBoundedDegenerateSet_iff.mp p.2 with ⟨hconn, hord, _⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp (hemb p) with ⟨hf_inj, hf_hom⟩
    have hcard_img : (imgEdges p).card = p.1.edges.card :=
      card_image_of_injective _ (Finset.image_injective hf_inj)
    have hsub : imgEdges p ⊆ Γ.edges := fun e he => by
      rcases mem_image.mp he with ⟨e', he', rfl⟩; exact hf_hom.image_mem he'
    have h1 : 1 ≤ p.1.edges.card := by
      rcases exists_edge_mem_of_isConnected (by omega : 2 ≤ n) hconn ⟨0, by omega⟩ with ⟨e, he, _⟩
      exact card_pos.mpr ⟨e, he⟩
    have h2 : p.1.edges.card ≤ D * n :=
      card_edges_le_of_isDegenerateOrdering (by omega : 1 ≤ r) hord
    have h3 : ((imgEdges p).biUnion id).card = n := by
      rw [himg_biUnion p, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
    exact mem_filter.mpr ⟨mem_powerset.mpr hsub, hcard_img ▸ h1, hcard_img ▸ h2, h3⟩
  have hT_card : T.card ≤ ∑ q ∈ Icc 1 (D * n), (Γ.edges.card).choose q := by
    have hsub : T ⊆ (Icc 1 (D * n)).biUnion (fun q => Γ.edges.powersetCard q) := fun E hE => by
      rcases mem_filter.mp hE with ⟨hpow, h1, h2, _⟩
      exact mem_biUnion.mpr ⟨E.card, mem_Icc.mpr ⟨h1, h2⟩,
        mem_powersetCard.mpr ⟨mem_powerset.mp hpow, rfl⟩⟩
    calc
      T.card ≤ ∑ q ∈ Icc 1 (D * n), (Γ.edges.powersetCard q).card :=
        (card_le_card hsub).trans card_biUnion_le
      _ = ∑ q ∈ Icc 1 (D * n), (Γ.edges.card).choose q := by simp [card_powersetCard]
  rw [← card_attach, card_eq_sum_card_fiberwise himg_mem]
  calc
    ∑ E ∈ T, (S.filter fun p => imgEdges p = E).card
        ≤ ∑ _E ∈ T, n.factorial := by
      refine sum_le_sum fun E hE => ?_
      have hE_card : (E.biUnion id).card = n := (mem_filter.mp hE).2.2.2
      refine card_le_factorial_of_inj_equiv (β := {v : V // v ∈ E.biUnion id}) (by simp [hE_card])
        (fun p hp => Equiv.ofBijective (fun i => ⟨emb p i, by
          rw [← (mem_filter.mp hp).2, himg_biUnion p]; exact mem_image_of_mem _ (mem_univ i)⟩) <| by
            rw [Fintype.bijective_iff_injective_and_card]
            exact ⟨fun i j h => (TauCeti.UniformHypergraph.isEmbed_iff.mp (hemb p)).1
              (congrArg Subtype.val h), by simp [hE_card]⟩)
        (fun p₁ h₁ p₂ h₂ hEq => ?_)
      have hf_eq : emb p₁ = emb p₂ := funext fun i => congrArg Subtype.val (Equiv.congr_fun hEq i)
      have hedge : imgEdges p₁ = imgEdges p₂ := (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
      have hf1_inj := (TauCeti.UniformHypergraph.isEmbed_iff.mp (hemb p₁)).1
      have hp_edges : p₁.1.edges = p₂.1.edges :=
        Finset.image_injective (Finset.image_injective hf1_inj)
          (by simpa [imgEdges, hf_eq] using hedge)
      exact Subtype.ext (TauCeti.UniformHypergraph.ext hp_edges)
    _ = T.card * n.factorial := by rw [sum_const, smul_eq_mul]
    _ ≤ (∑ q ∈ Icc 1 (D * n), (Γ.edges.card).choose q) * n.factorial :=
      Nat.mul_le_mul_right _ hT_card

/-! ### Lower bound on the family size by sequential construction -/

private def edgeCap (r D m k : ℕ) : ℕ :=
  if k ≤ m then k - r + 1 else (m - r + 1) + (k - m) * D

private noncomputable def goodHypergraphs (r D m k : ℕ) :
    Finset (TauCeti.UniformHypergraph r (Fin k)) :=
  @Finset.filter _
    (fun H => H.IsConnected ∧ IsDegenerateOrdering H D (Equiv.refl (Fin k)) ∧
      (∀ v : Fin k, H.degree v ≤ r * D + 1) ∧ H.edges.card ≤ edgeCap r D m k)
    (Classical.decPred _) (allUniformHypergraphs r k)

private lemma mem_goodHypergraphs_iff {r D m k : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin k)} :
    H ∈ goodHypergraphs r D m k ↔
      H.IsConnected ∧ IsDegenerateOrdering H D (Equiv.refl (Fin k)) ∧
        (∀ v : Fin k, H.degree v ≤ r * D + 1) ∧ H.edges.card ≤ edgeCap r D m k := by
  rw [goodHypergraphs, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (mem_allUniformHypergraphs H)

private def liftEdge {k : ℕ} (e : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  e.map Fin.castSuccEmb

private def newEdge {k : ℕ} (b : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  insert (Fin.last k) (liftEdge b)

private lemma last_notMem_liftEdge {k : ℕ} (s : Finset (Fin k)) :
    Fin.last k ∉ liftEdge s := by
  intro hmem
  rcases mem_map.mp hmem with ⟨u, _, hu⟩
  exact (Fin.castSucc_lt_last u).ne hu

private lemma liftEdge_inj {k : ℕ} : Function.Injective (@liftEdge k) :=
  Finset.map_injective Fin.castSuccEmb

private lemma newEdge_inj {k : ℕ} : Function.Injective (@newEdge k) := by
  intro b₁ b₂ hEq
  have herase := congrArg (fun s => s.erase (Fin.last k)) hEq
  simp only [newEdge, erase_insert (last_notMem_liftEdge _)] at herase
  exact liftEdge_inj herase

private def extendHypergraph {r k : ℕ} (hr : 1 ≤ r) (H : TauCeti.UniformHypergraph r (Fin k))
    (B : Finset (Finset (Fin k))) (hB : ∀ b ∈ B, b.card = r - 1) :
    TauCeti.UniformHypergraph r (Fin (k + 1)) where
  edges := H.edges.image liftEdge ∪ B.image newEdge
  edge_card := by
    intro e he
    rcases mem_union.mp he with h1 | h2
    · rcases mem_image.mp h1 with ⟨f, hf, rfl⟩; rw [liftEdge, card_map]; exact H.edge_card f hf
    · rcases mem_image.mp h2 with ⟨b, hb, rfl⟩
      rw [newEdge, card_insert_of_notMem (last_notMem_liftEdge b), liftEdge, card_map, hB b hb]
      omega

private lemma extendHypergraph_inj {r k : ℕ} (hr : 1 ≤ r)
    {H₁ H₂ : TauCeti.UniformHypergraph r (Fin k)} {B₁ B₂ : Finset (Finset (Fin k))}
    {hB₁ : ∀ b ∈ B₁, b.card = r - 1} {hB₂ : ∀ b ∈ B₂, b.card = r - 1}
    (hEq : extendHypergraph hr H₁ B₁ hB₁ = extendHypergraph hr H₂ B₂ hB₂) :
    H₁ = H₂ ∧ B₁ = B₂ := by
  have hedges : (extendHypergraph hr H₁ B₁ hB₁).edges =
      (extendHypergraph hr H₂ B₂ hB₂).edges := congrArg TauCeti.UniformHypergraph.edges hEq
  have hH : H₁.edges = H₂.edges := by
    ext e
    have hm : liftEdge e ∈ (extendHypergraph hr H₁ B₁ hB₁).edges ↔
        liftEdge e ∈ (extendHypergraph hr H₂ B₂ hB₂).edges := by rw [hedges]
    have hiff : ∀ (H B : Finset (Finset (Fin k))),
        liftEdge e ∈ H.image liftEdge ∪ B.image newEdge ↔ e ∈ H := fun H B => by
      simp only [mem_union, mem_image]
      refine ⟨?_, fun he => Or.inl ⟨e, he, rfl⟩⟩
      rintro (⟨f, hf, hfe⟩ | ⟨b, _, hbe⟩)
      · exact liftEdge_inj hfe ▸ hf
      · exact absurd (hbe ▸ mem_insert_self _ _) (last_notMem_liftEdge e)
    simpa [extendHypergraph, hiff] using hm
  have hB : B₁ = B₂ := by
    ext b
    have hm : newEdge b ∈ (extendHypergraph hr H₁ B₁ hB₁).edges ↔
        newEdge b ∈ (extendHypergraph hr H₂ B₂ hB₂).edges := by rw [hedges]
    have hiff : ∀ (H B : Finset (Finset (Fin k))),
        newEdge b ∈ H.image liftEdge ∪ B.image newEdge ↔ b ∈ B := fun H B => by
      simp only [mem_union, mem_image]
      refine ⟨?_, fun hb => Or.inr ⟨b, hb, rfl⟩⟩
      rintro (⟨f, _, hfe⟩ | ⟨b', hb', hbb⟩)
      · exact absurd (hfe.symm ▸ mem_insert_self _ _) (last_notMem_liftEdge f)
      · exact newEdge_inj hbb ▸ hb'
    simpa [extendHypergraph, hiff] using hm
  exact ⟨TauCeti.UniformHypergraph.ext hH, hB⟩

private lemma extendHypergraph_mem_good {r D m k : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    {H : TauCeti.UniformHypergraph r (Fin k)} (hH : H ∈ goodHypergraphs r D m k)
    {B : Finset (Finset (Fin k))} (hB_card : ∀ b ∈ B, b.card = r - 1)
    (hB_ne : B.Nonempty) (hB_le : B.card ≤ D)
    (hB_deg : ∀ v : Fin k, H.degree v + (B.filter (v ∈ ·)).card ≤ r * D + 1)
    (hB_edges : H.edges.card + B.card ≤ edgeCap r D m (k + 1)) :
    extendHypergraph (by omega : 1 ≤ r) H B hB_card ∈ goodHypergraphs r D m (k + 1) := by
  rcases mem_goodHypergraphs_iff.mp hH with ⟨hconn, hord, _, _⟩
  let G := extendHypergraph (by omega : 1 ≤ r) H B hB_card
  rw [mem_goodHypergraphs_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isConnected_iff_reflTransGen] at hconn ⊢
    have hlift : ∀ a b : Fin k,
        Relation.ReflTransGen (fun x y => ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e) a b →
        Relation.ReflTransGen (fun x y => ∃ e ∈ G.edges, x ∈ e ∧ y ∈ e)
          (Fin.castSucc a) (Fin.castSucc b) := fun a b hab => by
      induction hab with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he, ha, hb⟩
        exact ih.tail ⟨liftEdge e, mem_union_left _ (mem_image_of_mem _ he),
          mem_map_of_mem _ ha, mem_map_of_mem _ hb⟩
    rcases hB_ne with ⟨b₀, hb₀⟩
    rcases card_pos.mp (by have := hB_card b₀ hb₀; omega : 0 < b₀.card) with ⟨u₀, hu₀⟩
    have hedge₀ : newEdge b₀ ∈ G.edges := mem_union_right _ (mem_image_of_mem _ hb₀)
    have hto : ∀ x : Fin (k + 1),
        Relation.ReflTransGen (fun a b => ∃ e ∈ G.edges, a ∈ e ∧ b ∈ e) x (Fin.last k) :=
      Fin.lastCases .refl fun a => (hlift a u₀ (hconn.2 a u₀)).tail
        ⟨newEdge b₀, hedge₀, mem_insert_of_mem (mem_map_of_mem _ hu₀), mem_insert_self _ _⟩
    have hfrom : ∀ x : Fin (k + 1),
        Relation.ReflTransGen (fun a b => ∃ e ∈ G.edges, a ∈ e ∧ b ∈ e) (Fin.last k) x :=
      Fin.lastCases .refl fun a => Relation.ReflTransGen.head
        ⟨newEdge b₀, hedge₀, mem_insert_self _ _, mem_insert_of_mem (mem_map_of_mem _ hu₀)⟩
        (hlift u₀ a (hconn.2 u₀ a))
    exact ⟨⟨Fin.last k⟩, fun u v => (hto u).trans (hfrom v)⟩
  · rw [isDegenerateOrdering_def] at hord ⊢
    refine Fin.lastCases ?_ fun j => ?_
    · have hsub : backLink G (Equiv.refl (Fin (k + 1))) (Fin.last k) ⊆ B.image liftEdge := by
        intro s hs
        rcases mem_link_iff.mp (mem_backLink_iff.mp hs).1 with ⟨hns, hins⟩
        simp only [Equiv.refl_apply] at hns hins
        rcases mem_union.mp hins with h1 | h2
        · rcases mem_image.mp h1 with ⟨f, _, hfe⟩
          exact absurd (hfe.symm ▸ mem_insert_self _ _) (last_notMem_liftEdge f)
        · rcases mem_image.mp h2 with ⟨b, hb, hbe⟩
          have he := congrArg (fun t => t.erase (Fin.last k)) hbe
          rw [newEdge, erase_insert (last_notMem_liftEdge b), erase_insert hns] at he
          exact mem_image.mpr ⟨b, hb, he⟩
      exact (card_le_card hsub).trans (card_image_le.trans hB_le)
    · have hsub : backLink G (Equiv.refl (Fin (k + 1))) (Fin.castSucc j) ⊆
          (backLink H (Equiv.refl (Fin k)) j).image liftEdge := by
        intro s hs
        rcases mem_backLink_iff.mp hs with ⟨hs_link, hs_lt⟩
        rcases mem_link_iff.mp hs_link with ⟨hns, hins⟩
        simp only [Equiv.refl_apply, Equiv.refl_symm] at hs_lt hns hins
        rcases mem_union.mp hins with h1 | h2
        · rcases mem_image.mp h1 with ⟨f, hf, hfe⟩
          have hjf : j ∈ f := by
            rcases Finset.mem_map.mp (hfe ▸ mem_insert_self _ _) with ⟨u, hu, hEq⟩
            exact Fin.castSuccEmb.injective hEq ▸ hu
          refine mem_image.mpr ⟨f.erase j, mem_backLink_iff.mpr
            ⟨mem_link_iff.mpr ⟨notMem_erase j f, by
              simp only [Equiv.refl_apply]; rwa [insert_erase hjf]⟩, fun u hu => ?_⟩, ?_⟩
          · have hmem : Fin.castSucc u ∈ insert (Fin.castSucc j) s :=
              hfe.symm ▸ mem_map_of_mem _ (mem_erase.mp hu).2
            rcases mem_insert.mp hmem with hEq | hmem'
            · exact absurd (Fin.castSuccEmb.injective hEq) (mem_erase.mp hu).1
            · exact Fin.castSucc_lt_castSucc_iff.mp (hs_lt _ hmem')
          · have he := congrArg (fun t => t.erase (Fin.castSucc j)) hfe
            rw [erase_insert hns] at he; rw [← he]
            ext x; simp only [liftEdge, Finset.mem_map, mem_erase]
            refine ⟨fun ⟨u, ⟨huj, huf⟩, hx⟩ => ?_, fun ⟨hxj, u, huf, hx⟩ => ?_⟩
            · exact ⟨fun h => huj (Fin.castSuccEmb.injective (hx.trans h)), ⟨u, huf, hx⟩⟩
            · exact ⟨u, ⟨fun h => hxj (hx ▸ congrArg _ h), huf⟩, hx⟩
        · rcases mem_image.mp h2 with ⟨b, _, hbe⟩
          have hlast_in : Fin.last k ∈ insert (Fin.castSucc j) s :=
            hbe ▸ mem_insert_self _ _
          rcases mem_insert.mp hlast_in with hEq | hmem'
          · exact absurd hEq.symm (Fin.castSucc_lt_last j).ne
          · exact absurd (hs_lt _ hmem') (not_lt_of_ge (Fin.le_last _))
      exact (card_le_card hsub).trans (card_image_le.trans (hord j))
  · refine Fin.lastCases ?_ fun u => ?_
    · rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
      have hsub : G.edges.filter (Fin.last k ∈ ·) ⊆ B.image newEdge := fun e he => by
        rcases mem_filter.mp he with ⟨heG, hmem⟩
        rcases mem_union.mp heG with h1 | h2
        · rcases mem_image.mp h1 with ⟨f, _, rfl⟩; exact absurd hmem (last_notMem_liftEdge f)
        · exact h2
      have hle1 : (G.edges.filter (Fin.last k ∈ ·)).card ≤ D :=
        (card_le_card hsub).trans (card_image_le.trans hB_le)
      nlinarith
    · rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
      have hsub : G.edges.filter (Fin.castSucc u ∈ ·) ⊆
          (H.incEdges u).image liftEdge ∪ (B.filter (u ∈ ·)).image newEdge := fun e he => by
        rcases mem_filter.mp he with ⟨heG, hu_mem⟩
        rcases mem_union.mp heG with h1 | h2
        · rcases mem_image.mp h1 with ⟨f, hf, rfl⟩
          rcases mem_map.mp hu_mem with ⟨w, hw, hEq⟩
          exact mem_union_left _ (mem_image_of_mem _
            (TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
              ⟨hf, Fin.castSuccEmb.injective hEq ▸ hw⟩))
        · rcases mem_image.mp h2 with ⟨b, hb, rfl⟩
          rcases mem_insert.mp hu_mem with hEq | hmem
          · exact absurd hEq (Fin.castSucc_lt_last u).ne
          · rcases mem_map.mp hmem with ⟨w, hw, hEq⟩
            exact mem_union_right _ (mem_image_of_mem _
              (mem_filter.mpr ⟨hb, Fin.castSuccEmb.injective hEq ▸ hw⟩))
      calc
        (G.edges.filter (Fin.castSucc u ∈ ·)).card
            ≤ ((H.incEdges u).image liftEdge).card + ((B.filter (u ∈ ·)).image newEdge).card :=
          (card_le_card hsub).trans (card_union_le _ _)
        _ ≤ (H.incEdges u).card + (B.filter (u ∈ ·)).card :=
          add_le_add card_image_le card_image_le
        _ ≤ r * D + 1 := by rw [← TauCeti.UniformHypergraph.degree_def]; exact hB_deg u
  · exact (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans hB_edges)

private lemma card_goodHypergraphs_base {r D m : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) (hm : r ≤ m) :
    1 ≤ (goodHypergraphs r D m r).card := by
  let H₀ : TauCeti.UniformHypergraph r (Fin r) :=
    ⟨{univ}, fun e he => by rw [mem_singleton.mp he, card_univ, Fintype.card_fin]⟩
  have hdeg : ∀ v : Fin r, H₀.degree v ≤ 1 := fun v => by
    rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
    exact (card_filter_le _ _).trans (by simp [H₀])
  refine card_pos.mpr ⟨H₀, mem_goodHypergraphs_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [isConnected_iff_reflTransGen]
    exact ⟨⟨⟨0, by omega⟩⟩, fun u v =>
      Relation.ReflTransGen.single ⟨univ, mem_singleton_self _, mem_univ u, mem_univ v⟩⟩
  · rw [isDegenerateOrdering_def]
    intro i
    have h1 : (backLink H₀ (Equiv.refl (Fin r)) i).card ≤ H₀.degree i := by
      rw [← card_link_eq_degree]; exact card_le_card (backLink_subset_link _ _ _)
    exact (h1.trans (hdeg i)).trans hD
  · intro v; have := hdeg v; omega
  · simp [H₀, edgeCap, hm]

private lemma card_goodHypergraphs_step_early {r D m k : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    (hrk : r ≤ k) (hkm : k < m) :
    (goodHypergraphs r D m k).card ≤ (goodHypergraphs r D m (k + 1)).card := by
  classical
  have hex : ∀ H ∈ goodHypergraphs r D m k,
      ∃ b : Finset (Fin k), b.card = r - 1 ∧ ∀ v ∈ b, H.degree v ≤ r * D := by
    intro H hH
    have hedges : H.edges.card ≤ k - r + 1 := by
      simpa [edgeCap, le_of_lt hkm] using (mem_goodHypergraphs_iff.mp hH).2.2.2
    have havail := card_filter_le_mul_ge (M := r * D) H.degree (S := r * (k - r + 1))
      (H.sum_degree_eq_mul_card_edges.le.trans (Nat.mul_le_mul_left r hedges))
    have hge : r - 1 ≤ ((univ : Finset (Fin k)).filter fun v => H.degree v ≤ r * D).card := by
      set a := ((univ : Finset (Fin k)).filter fun v => H.degree v ≤ r * D).card
      by_contra hlt; push Not at hlt
      have h1 : a ≤ r - 2 := by omega
      have hr_z : (2 : ℤ) ≤ r := by omega
      have hD_z : (1 : ℤ) ≤ D := by omega
      have hrk_z : (r : ℤ) ≤ k := by omega
      zify [hr, hrk] at havail h1
      have hmul1 : (a : ℤ) * ((r : ℤ) * (D : ℤ) + 1) ≤ ((r : ℤ) - 2) * ((r : ℤ) * (D : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right h1 (by nlinarith)
      have hmul2 : ((r : ℤ) * ((D : ℤ) - 1) + 1) * (r : ℤ) ≤
          ((r : ℤ) * ((D : ℤ) - 1) + 1) * (k : ℤ) :=
        mul_le_mul_of_nonneg_left hrk_z (by nlinarith)
      nlinarith
    rcases exists_subset_card_eq hge with ⟨b, hb_sub, hb_card⟩
    exact ⟨b, hb_card, fun v hv => (mem_filter.mp (hb_sub hv)).2⟩
  let f : {H // H ∈ goodHypergraphs r D m k} → TauCeti.UniformHypergraph r (Fin (k + 1)) :=
    fun p => extendHypergraph (by omega : 1 ≤ r) p.1 {Classical.choose (hex p.1 p.2)}
      (fun b hb => by rw [mem_singleton.mp hb]; exact (Classical.choose_spec (hex p.1 p.2)).1)
  have hf_mem : ∀ p, f p ∈ goodHypergraphs r D m (k + 1) := fun p => by
    have hspec := Classical.choose_spec (hex p.1 p.2)
    have hH_edges := (mem_goodHypergraphs_iff.mp p.2).2.2.2
    have hH_deg := (mem_goodHypergraphs_iff.mp p.2).2.2.1
    refine extendHypergraph_mem_good hr hD p.2 _ (singleton_nonempty _) (by simp [hD]) (fun v => ?_)
      ?_
    · by_cases hv : v ∈ Classical.choose (hex p.1 p.2)
      · have := hspec.2 v hv
        rw [filter_singleton, ite_eq_left_iff.mpr (fun h => absurd hv h), card_singleton]
        omega
      · have := hH_deg v
        rw [filter_singleton, ite_eq_right_iff.mpr (fun h => absurd h hv), card_empty]
        omega
    · have hcap1 : edgeCap r D m k = k - r + 1 := by
        rw [edgeCap]; exact ite_eq_left_iff.mpr (fun h => absurd (le_of_lt hkm) h)
      have hcap2 : edgeCap r D m (k + 1) = k + 1 - r + 1 := by
        rw [edgeCap]; exact ite_eq_left_iff.mpr (fun h => absurd hkm h)
      rw [hcap1] at hH_edges
      rw [hcap2, card_singleton]
      omega
  have hf_inj : Function.Injective f := fun p₁ p₂ hEq =>
    Subtype.ext (extendHypergraph_inj (by omega : 1 ≤ r) hEq).1
  calc
    (goodHypergraphs r D m k).card = ((goodHypergraphs r D m k).attach.image f).card := by
      rw [card_image_of_injective _ hf_inj, card_attach]
    _ ≤ (goodHypergraphs r D m (k + 1)).card := card_le_card fun G hG => by
      rcases mem_image.mp hG with ⟨p, _, rfl⟩; exact hf_mem p

/-- Joint non-vacuity witness for the lower bound class: whenever `2 ≤ r`, `1 ≤ D`, and `r ≤ n`,
`BoundedDegDegenerateClass r n D (r * D + 1)` contains a connected hypergraph with nonempty edge
set, and the complete `r`-uniform hypergraph on `Fin n` is universal for the class. -/
theorem thm_lower_bd_nonvacuous {r D n : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) (hn : r ≤ n) :
    (∃ H ∈ BoundedDegDegenerateClass r n D (r * D + 1), H.IsConnected ∧ H.edges.Nonempty) ∧
      IsUniversalFor (BoundedDegDegenerateClass r n D (r * D + 1))
        (TauCeti.UniformHypergraph.complete r (Fin n)) := by
  have hcard : ∀ k : ℕ, r ≤ k → k ≤ n → 1 ≤ (goodHypergraphs r D n k).card := by
    intro k hrk hkn
    induction k, hrk using Nat.le_induction with
    | base => exact card_goodHypergraphs_base hr hD hn
    | succ j hrj ih =>
      exact (ih (by omega)).trans (card_goodHypergraphs_step_early hr hD hrj (by omega))
  rcases card_pos.mp (hcard n hn le_rfl) with ⟨H, hH⟩
  rcases mem_goodHypergraphs_iff.mp hH with ⟨hconn, hord, hdeg, _⟩
  rcases exists_edge_mem_of_isConnected (by omega : 2 ≤ n) hconn ⟨0, by omega⟩ with ⟨e, he, _⟩
  refine ⟨⟨H, mem_boundedDegDegenerateClass_iff.mpr ⟨isDegenerate_of_isDegenerateOrdering hord,
    hdeg⟩, hconn, ⟨e, he⟩⟩, ?_⟩
  rw [isUniversalFor_def]
  exact fun _ _ => TauCeti.UniformHypergraph.embeds_iff.mpr ⟨id,
    TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨Function.injective_id,
      TauCeti.UniformHypergraph.isHom_complete_right_of_injective Function.injective_id⟩⟩

private noncomputable def validSeqs (r D k t : ℕ) (H : TauCeti.UniformHypergraph r (Fin k)) :
    Finset (Fin t → Finset (Fin k)) :=
  @Finset.filter _
    (fun s => Function.Injective s ∧
      ∀ v : Fin k, H.degree v + (univ.filter fun j : Fin t => v ∈ s j).card ≤ r * D + 1)
    (Classical.decPred _)
    (Fintype.piFinset fun _ : Fin t => (univ : Finset (Fin k)).powersetCard (r - 1))

private lemma mem_validSeqs_iff {r D k t : ℕ} {H : TauCeti.UniformHypergraph r (Fin k)}
    {s : Fin t → Finset (Fin k)} :
    s ∈ validSeqs r D k t H ↔
      (∀ j : Fin t, (s j).card = r - 1) ∧ Function.Injective s ∧
        ∀ v : Fin k, H.degree v + (univ.filter fun j : Fin t => v ∈ s j).card ≤ r * D + 1 := by
  classical
  simp [validSeqs, Fintype.mem_piFinset, mem_powersetCard]

private lemma card_validSeqs_ge {r D m k t : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    (hrm : r ≤ m) (hmk : m ≤ k) (ht : t ≤ D)
    {H : TauCeti.UniformHypergraph r (Fin k)} (hH : H ∈ goodHypergraphs r D m k) :
    (((k + r * D) / (r * D + 1)).choose (r - 1) - D) ^ t ≤ (validSeqs r D k t H).card := by
  classical
  induction t with
  | zero =>
    have hdeg := (mem_goodHypergraphs_iff.mp hH).2.2.1
    rw [pow_zero]
    exact card_pos.mpr ⟨Fin.elim0, mem_validSeqs_iff.mpr
      ⟨fun j => j.elim0, fun j => j.elim0, fun v => by simpa using hdeg v⟩⟩
  | succ t ih =>
    let A := (k + r * D) / (r * D + 1)
    let M := A.choose (r - 1) - D
    let ext : (Fin t → Finset (Fin k)) → Finset (Finset (Fin k)) := fun s =>
      ((univ : Finset (Fin k)).powersetCard (r - 1)).filter fun b =>
        b ∉ univ.image s ∧
        ∀ v ∈ b, H.degree v + (univ.filter fun j : Fin t => v ∈ s j).card ≤ r * D
    have hext_card : ∀ s ∈ validSeqs r D k t H, M ≤ (ext s).card := by
      intro s hs
      have hs_card := (mem_validSeqs_iff.mp hs).1
      let deg : Fin k → ℕ := fun v => H.degree v + (univ.filter fun j : Fin t => v ∈ s j).card
      have hsum_deg : ∑ v : Fin k, deg v = r * H.edges.card + t * (r - 1) := by
        simp only [deg, sum_add_distrib, H.sum_degree_eq_mul_card_edges]
        congr 1
        calc
          ∑ v : Fin k, (univ.filter fun j : Fin t => v ∈ s j).card
              = ∑ v : Fin k, ∑ j : Fin t, if v ∈ s j then 1 else 0 :=
            sum_congr rfl fun _ _ => card_filter _ _
          _ = ∑ j : Fin t, ∑ v : Fin k, if v ∈ s j then 1 else 0 := sum_comm
          _ = ∑ j : Fin t, (s j).card := sum_congr rfl fun _ _ => by rw [← card_filter]; simp
          _ = ∑ _j : Fin t, (r - 1) := sum_congr rfl fun j _ => hs_card j
          _ = t * (r - 1) := by simp
      have hedges : H.edges.card + t ≤ (k - 1) * D := by
        have hH_edges := (mem_goodHypergraphs_iff.mp hH).2.2.2
        have hcap : edgeCap r D m k ≤ (m - r + 1) + (k - m) * D := by
          rw [edgeCap]; split_ifs with hle
          · have hkm : k = m := le_antisymm hle hmk; subst hkm; simp
          · exact le_rfl
        have h1 : H.edges.card ≤ (m - r + 1) + (k - m) * D := hH_edges.trans hcap
        have h2 : m - r ≤ (m - 2) * D :=
          (by omega : m - r ≤ m - 2).trans (by simpa using Nat.mul_le_mul_left (m - 2) hD)
        have h3 : (m - 2) * D + (k - m) * D + D = (k - 1) * D := by
          calc
            (m - 2) * D + (k - m) * D + D = ((m - 2) + (k - m) + 1) * D := by ring
            _ = (k - 1) * D := by congr 1; omega
        omega
      have hsum_le : ∑ v : Fin k, deg v ≤ r * D * (k - 1) := by
        rw [hsum_deg]
        have h1 : t * (r - 1) ≤ t * r := Nat.mul_le_mul_left t (by omega)
        have h2 : r * H.edges.card + t * r = r * (H.edges.card + t) := by ring
        have h3 : r * (H.edges.card + t) ≤ r * ((k - 1) * D) := Nat.mul_le_mul_left r hedges
        linarith
      let avail := (univ : Finset (Fin k)).filter fun v => deg v ≤ r * D
      have havail : k * (r * D + 1) ≤ avail.card * (r * D + 1) + r * D * (k - 1) :=
        card_filter_le_mul_ge (M := r * D) deg hsum_le
      have havail_mul : k + r * D ≤ avail.card * (r * D + 1) := by
        have hk1 : 1 ≤ k := by omega
        zify [hk1] at havail ⊢; nlinarith
      have hA_le : A ≤ avail.card := Nat.div_le_of_le_mul (by linarith)
      have hsub_ext : avail.powersetCard (r - 1) \ univ.image s ⊆ ext s := fun b hb => by
        rcases mem_sdiff.mp hb with ⟨hb_pow, hb_ni⟩
        rcases mem_powersetCard.mp hb_pow with ⟨hb_sub, hb_card⟩
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hb_card⟩, hb_ni,
          fun v hv => (mem_filter.mp (hb_sub hv)).2⟩
      have hcard_s : (univ.image s).card ≤ D :=
        card_image_le.trans (by simp; omega)
      have hch_le : A.choose (r - 1) ≤ avail.card.choose (r - 1) := Nat.choose_le_choose _ hA_le
      calc
        M ≤ avail.card.choose (r - 1) - (univ.image s).card := by omega
        _ = (avail.powersetCard (r - 1)).card - (univ.image s).card := by rw [card_powersetCard]
        _ ≤ (avail.powersetCard (r - 1) \ univ.image s).card := le_card_sdiff _ _
        _ ≤ (ext s).card := card_le_card hsub_ext
    let φ : (Σ _s : Fin t → Finset (Fin k), Finset (Fin k)) → (Fin (t + 1) → Finset (Fin k)) :=
      fun p => Fin.snoc p.1 p.2
    have hφ_mem : ∀ p ∈ (validSeqs r D k t H).sigma ext, φ p ∈ validSeqs r D k (t + 1) H := by
      rintro ⟨s, b⟩ hp
      rcases mem_sigma.mp hp with ⟨hs, hb⟩
      rcases mem_validSeqs_iff.mp hs with ⟨hs_card, hs_inj, hs_deg⟩
      rcases mem_filter.mp hb with ⟨hb_pow, hb_ni, hb_deg⟩
      rw [mem_validSeqs_iff]
      refine ⟨Fin.lastCases (by simpa [φ] using (mem_powersetCard.mp hb_pow).2)
        (fun i => by simpa [φ] using hs_card i), fun i j => ?_, fun v => ?_⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hEq' => ?_) j
          simp only [φ, Fin.snoc_last, Fin.snoc_castSucc] at hEq'
          exact absurd (mem_image.mpr ⟨j', mem_univ _, hEq'.symm⟩) hb_ni
        · refine Fin.lastCases (fun hEq' => ?_) (fun j' hEq' => ?_) j
          · simp only [φ, Fin.snoc_last, Fin.snoc_castSucc] at hEq'
            exact absurd (mem_image.mpr ⟨i', mem_univ _, hEq'⟩) hb_ni
          · simp only [φ, Fin.snoc_castSucc] at hEq'
            exact congrArg Fin.castSucc (hs_inj hEq')
      · have hcnt : (univ.filter fun j : Fin (t + 1) => v ∈ φ ⟨s, b⟩ j).card =
            (univ.filter fun j : Fin t => v ∈ s j).card + if v ∈ b then 1 else 0 := by
          rw [card_filter, Fin.sum_univ_castSucc, card_filter]
          simp only [φ, Fin.snoc_last, Fin.snoc_castSucc]
        rw [hcnt]
        split_ifs with hv
        · dsimp only at hb_deg; have := hb_deg v hv; omega
        · have := hs_deg v; omega
    have hφ_inj : Set.InjOn φ ((validSeqs r D k t H).sigma ext) := by
      rintro ⟨s₁, b₁⟩ _ ⟨s₂, b₂⟩ _ hEq
      have hb : b₁ = b₂ := by simpa [φ] using congrFun hEq (Fin.last t)
      have hs : s₁ = s₂ := funext fun i => by simpa [φ] using congrFun hEq (Fin.castSucc i)
      subst hb; subst hs; rfl
    calc
      M ^ (t + 1) = M ^ t * M := pow_succ M t
      _ ≤ (validSeqs r D k t H).card * M := Nat.mul_le_mul_right M (ih (Nat.le_of_succ_le ht))
      _ = ∑ _s ∈ validSeqs r D k t H, M := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ validSeqs r D k t H, (ext s).card := sum_le_sum hext_card
      _ = (((validSeqs r D k t H).sigma ext).image φ).card := by
        rw [card_image_of_injOn hφ_inj, card_sigma]
      _ ≤ (validSeqs r D k (t + 1) H).card := card_le_card fun s hs => by
        rcases mem_image.mp hs with ⟨p, hp, rfl⟩; exact hφ_mem p hp

private lemma card_goodHypergraphs_step_late {r D m k : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    (hrm : r ≤ m) (hmk : m ≤ k) :
    (goodHypergraphs r D m k).card *
        (((k + r * D) / (r * D + 1)).choose (r - 1) - D) ^ D ≤
      D.factorial * (goodHypergraphs r D m (k + 1)).card := by
  classical
  let validSets : TauCeti.UniformHypergraph r (Fin k) → Finset (Finset (Finset (Fin k))) :=
    fun H => (((univ : Finset (Fin k)).powersetCard (r - 1)).powersetCard D).filter fun B =>
      ∀ v : Fin k, H.degree v + (B.filter (v ∈ ·)).card ≤ r * D + 1
  have hfiber : ∀ H ∈ goodHypergraphs r D m k,
      (validSeqs r D k D H).card ≤ D.factorial * (validSets H).card := by
    intro H _
    have hmap : ∀ s ∈ validSeqs r D k D H, univ.image s ∈ validSets H := fun s hs => by
      rcases mem_validSeqs_iff.mp hs with ⟨hs_card, hs_inj, hs_deg⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun b hb => ?_, ?_⟩, fun v => ?_⟩
      · rcases mem_image.mp hb with ⟨j, _, rfl⟩
        exact mem_powersetCard.mpr ⟨subset_univ _, hs_card j⟩
      · rw [card_image_of_injective _ hs_inj, card_univ, Fintype.card_fin]
      · rw [filter_image, card_image_of_injective _ hs_inj]; exact hs_deg v
    rw [card_eq_sum_card_fiberwise hmap]
    calc
      ∑ B ∈ validSets H, ((validSeqs r D k D H).filter fun s => univ.image s = B).card
          ≤ ∑ _B ∈ validSets H, D.factorial := by
        refine sum_le_sum fun B hB => ?_
        have hB_card : B.card = D := (mem_powersetCard.mp (mem_filter.mp hB).1).2
        refine card_le_factorial_of_inj_equiv (β := {b : Finset (Fin k) // b ∈ B})
          (by simp [hB_card])
          (fun s hs => Equiv.ofBijective (fun j => ⟨s j, (mem_filter.mp hs).2 ▸
            mem_image_of_mem s (mem_univ j)⟩) <| by
              rw [Fintype.bijective_iff_injective_and_card]
              exact ⟨fun i j h => (mem_validSeqs_iff.mp (mem_filter.mp hs).1).2.1
                (congrArg Subtype.val h), by simp [hB_card]⟩)
          (fun s₁ _ s₂ _ hEq => funext fun j => congrArg Subtype.val (Equiv.congr_fun hEq j))
      _ = D.factorial * (validSets H).card := by rw [sum_const, smul_eq_mul, mul_comm]
  let P := (goodHypergraphs r D m k).sigma validSets
  let ψ : {p // p ∈ P} → TauCeti.UniformHypergraph r (Fin (k + 1)) := fun p =>
    extendHypergraph (by omega : 1 ≤ r) p.1.1 p.1.2 fun b hb =>
      (mem_powersetCard.mp ((mem_powersetCard.mp (mem_filter.mp
        (mem_sigma.mp p.2).2).1).1 hb)).2
  have hψ_mem : ∀ p : {p // p ∈ P}, ψ p ∈ goodHypergraphs r D m (k + 1) := by
    rintro ⟨⟨H, B⟩, hp⟩
    dsimp only [ψ]
    rcases mem_sigma.mp hp with ⟨hH, hB⟩
    rcases mem_filter.mp hB with ⟨hB_pow, hB_deg⟩
    have hB_card : B.card = D := (mem_powersetCard.mp hB_pow).2
    have hH_edges := (mem_goodHypergraphs_iff.mp hH).2.2.2
    refine extendHypergraph_mem_good hr hD hH _ (card_pos.mp (by omega)) (by omega) hB_deg ?_
    have hcap1 : edgeCap r D m k ≤ (m - r + 1) + (k - m) * D := by
      rw [edgeCap]; split_ifs with hle
      · have hkm : k = m := le_antisymm hle hmk; subst hkm; simp
      · exact le_rfl
    have hcap2 : edgeCap r D m (k + 1) = (m - r + 1) + (k + 1 - m) * D := by
      rw [edgeCap]; exact ite_eq_right_iff.mpr fun h => by omega
    have hmul : (k + 1 - m) * D = (k - m) * D + D := by
      rw [show k + 1 - m = (k - m) + 1 by omega, add_mul, one_mul]
    omega
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨H₁, B₁⟩, _⟩ ⟨⟨H₂, B₂⟩, _⟩ hEq
    rcases extendHypergraph_inj (by omega : 1 ≤ r) hEq with ⟨rfl, rfl⟩
    rfl
  have hsum_le : ∑ H ∈ goodHypergraphs r D m k, (validSets H).card ≤
      (goodHypergraphs r D m (k + 1)).card := by
    calc
      ∑ H ∈ goodHypergraphs r D m k, (validSets H).card = (P.attach.image ψ).card := by
        rw [card_image_of_injective _ hψ_inj, card_attach, card_sigma]
      _ ≤ (goodHypergraphs r D m (k + 1)).card := card_le_card fun G hG => by
        rcases mem_image.mp hG with ⟨p, _, rfl⟩; exact hψ_mem p
  calc
    (goodHypergraphs r D m k).card * (((k + r * D) / (r * D + 1)).choose (r - 1) - D) ^ D
        = ∑ _H ∈ goodHypergraphs r D m k,
            (((k + r * D) / (r * D + 1)).choose (r - 1) - D) ^ D := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ H ∈ goodHypergraphs r D m k, (validSeqs r D k D H).card :=
      sum_le_sum fun H hH => card_validSeqs_ge hr hD hrm hmk le_rfl hH
    _ ≤ ∑ H ∈ goodHypergraphs r D m k, D.factorial * (validSets H).card := sum_le_sum hfiber
    _ = D.factorial * ∑ H ∈ goodHypergraphs r D m k, (validSets H).card := (mul_sum _ _ _).symm
    _ ≤ D.factorial * (goodHypergraphs r D m (k + 1)).card := Nat.mul_le_mul_left _ hsum_le

private lemma card_connectedBoundedDegenerateSet_ge_prod {r D m n : ℕ}
    (hr : 2 ≤ r) (hD : 1 ≤ D) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∏ k ∈ Ico m n,
        ((((k + r * D) / (r * D + 1)).choose (r - 1) - D : ℕ) : ℝ) ^ D / (D.factorial : ℝ) ≤
      ((connectedBoundedDegenerateSet r n D).card : ℝ) := by
  have hsub : goodHypergraphs r D m n ⊆ connectedBoundedDegenerateSet r n D := fun H hH => by
    rcases mem_goodHypergraphs_iff.mp hH with ⟨h1, h2, h3, _⟩
    exact mem_connectedBoundedDegenerateSet_iff.mpr ⟨h1, h2, h3⟩
  have hbase_m : (1 : ℝ) ≤ ((goodHypergraphs r D m m).card : ℝ) := by
    have hnat : ∀ k, r ≤ k → k ≤ m → 1 ≤ (goodHypergraphs r D m k).card := by
      intro k hrk hkm
      induction k, hrk using Nat.le_induction with
      | base => exact card_goodHypergraphs_base hr hD hrm
      | succ j hrj ih =>
        exact (ih (Nat.le_of_succ_le hkm)).trans
          (card_goodHypergraphs_step_early hr hD hrj (Nat.lt_of_succ_le hkm))
    exact_mod_cast hnat m hrm le_rfl
  have hind : ∀ k, m ≤ k →
      ∏ j ∈ Ico m k,
          ((((j + r * D) / (r * D + 1)).choose (r - 1) - D : ℕ) : ℝ) ^ D / (D.factorial : ℝ) ≤
        ((goodHypergraphs r D m k).card : ℝ) := by
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base => simpa using hbase_m
    | succ j hmj ih =>
      rw [prod_Ico_succ_top hmj]
      have hcast : ((goodHypergraphs r D m j).card : ℝ) *
          ((((j + r * D) / (r * D + 1)).choose (r - 1) - D : ℕ) : ℝ) ^ D ≤
          (D.factorial : ℝ) * ((goodHypergraphs r D m (j + 1)).card : ℝ) := by
        exact_mod_cast card_goodHypergraphs_step_late hr hD hrm hmj
      have hstep : ((goodHypergraphs r D m j).card : ℝ) *
          (((((j + r * D) / (r * D + 1)).choose (r - 1) - D : ℕ) : ℝ) ^ D /
            (D.factorial : ℝ)) ≤ ((goodHypergraphs r D m (j + 1)).card : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos D))]
        linarith
      exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans hstep
  exact (hind n hmn).trans (Nat.cast_le.mpr (card_le_card hsub))

/-! ### Asymptotic helper estimates -/

private lemma eventually_extra_factor_le_two_pow {r D : ℕ} (hD : 1 ≤ D) :
    ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ) ^ ((Nat.sqrt n + 1) * (r - 1) * D) * ((D * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * n) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ : ℝ := 8 * ((r - 1 : ℕ) : ℝ) + 4 / (D : ℝ) + |Real.log (D : ℝ)| / (D : ℝ) + 1
  obtain ⟨U, hU⟩ := exists_nat_gt (max 2 (C₁ / Real.log 2))
  refine ⟨U ^ 4 + 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hu_ge : (U : ℝ) ≤ u := by
    have hU4 : ((U : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) := by
      have : (U : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (by omega : U ^ 4 ≤ n)
      linarith [show ((U : ℝ) ^ 2) ^ 2 = (U : ℝ) ^ 4 by ring]
    have h1 : (U : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (sq_nonneg _)).symm ▸ Real.sqrt_le_sqrt hU4
    exact (Real.sqrt_sq (Nat.cast_nonneg U)).symm ▸ Real.sqrt_le_sqrt h1
  have hu_ge2 : 2 ≤ u := le_trans (le_trans (le_max_left _ _) hU.le) hu_ge
  have hu4 : u ^ 4 = (n : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlog_n : Real.log (n : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ u ^ 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show (Nat.sqrt n) ^ 2 ≤ n by
      rw [sq]; exact Nat.sqrt_le n))
  have hDn_pos : (0 : ℝ) < ((D * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hD (by omega))
  refine (Real.log_le_log_iff (mul_pos (pow_pos hn_pos _) hDn_pos) (by positivity)).mp ?_
  rw [Real.log_mul (pow_pos hn_pos _).ne' hDn_pos.ne', Real.log_pow, Real.log_pow]
  have hlog_Dn : Real.log ((D * n : ℕ) : ℝ) = Real.log (D : ℝ) + Real.log (n : ℝ) := by
    push_cast; exact Real.log_mul hD_pos.ne' hn_pos.ne'
  rw [hlog_Dn]
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hterm1 : (((Nat.sqrt n + 1) * (r - 1) * D : ℕ) : ℝ) * Real.log (n : ℝ) ≤
      8 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * u ^ 3 := by
    push_cast
    have ha : ((Nat.sqrt n : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) * (D : ℝ) ≤
        (2 * u ^ 2) * ((r - 1 : ℕ) : ℝ) * (D : ℝ) := by
      have : (Nat.sqrt n : ℝ) + 1 ≤ 2 * u ^ 2 := by nlinarith
      have : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (D : ℝ) := by positivity
      nlinarith
    calc
      ((Nat.sqrt n : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * Real.log (n : ℝ)
          ≤ (2 * u ^ 2) * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * (4 * u) :=
        mul_le_mul ha hlog_n hlogn_nn (by positivity)
      _ = 8 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * u ^ 3 := by ring
  have hC₁_eq : C₁ * (D : ℝ) =
      8 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) + 4 + |Real.log (D : ℝ)| + (D : ℝ) := by
    dsimp [C₁]; field_simp [hD_pos.ne']
  have hC₁_le : C₁ ≤ u * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp (le_trans (le_trans (le_max_right _ _) hU.le) hu_ge)
  have hu3_ge1 : 1 ≤ u ^ 3 := by nlinarith
  have hlogD : Real.log (D : ℝ) ≤ |Real.log (D : ℝ)| * u ^ 3 :=
    (le_abs_self _).trans (by nlinarith [abs_nonneg (Real.log (D : ℝ))])
  have h4u : 4 * u ≤ 4 * u ^ 3 := by nlinarith
  have hsum : (((Nat.sqrt n + 1) * (r - 1) * D : ℕ) : ℝ) * Real.log (n : ℝ) +
      (Real.log (D : ℝ) + Real.log (n : ℝ)) ≤ C₁ * ((D : ℝ) * u ^ 3) := by
    have : C₁ * ((D : ℝ) * u ^ 3) = (C₁ * (D : ℝ)) * u ^ 3 := by ring
    rw [this, hC₁_eq]; nlinarith
  calc
    (((Nat.sqrt n + 1) * (r - 1) * D : ℕ) : ℝ) * Real.log (n : ℝ) +
        (Real.log (D : ℝ) + Real.log (n : ℝ))
        ≤ C₁ * ((D : ℝ) * u ^ 3) := hsum
    _ ≤ (u * Real.log 2) * ((D : ℝ) * u ^ 3) := mul_le_mul_of_nonneg_right hC₁_le (by positivity)
    _ = ((D * n : ℕ) : ℝ) * Real.log 2 := by push_cast; rw [← hu4]; ring

private lemma factor_lower_bound {r D k : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    (hk1 : 8 * r ^ 2 * (r * D + 1) ≤ k + r * D)
    (hk2 : 8 * D * (r - 1).factorial * (r * D + 1) ≤ k + r * D) :
    ((3 / 4 : ℝ) / ((D : ℝ) * ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) *
        (k : ℝ) ^ (r - 1)) ^ D ≤
      ((((k + r * D) / (r * D + 1)).choose (r - 1) - D : ℕ) : ℝ) ^ D / (D.factorial : ℝ) := by
  let A := (k + r * D) / (r * D + 1)
  have hA_real : (k : ℝ) / ((r * D + 1 : ℕ) : ℝ) ≤ (A : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hmod : (r * D + 1) * A + (k + r * D) % (r * D + 1) = k + r * D :=
      Nat.div_add_mod (k + r * D) (r * D + 1)
    have hlt : (k + r * D) % (r * D + 1) ≤ r * D := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have hnat : k ≤ A * (r * D + 1) := by rw [mul_comm]; omega
    exact_mod_cast hnat
  have hA_ge1 : 8 * r ^ 2 ≤ A := (Nat.le_div_iff_mul_le (by omega)).mpr hk1
  have hA_ge2 : 8 * D * (r - 1).factorial ≤ A := (Nat.le_div_iff_mul_le (by omega)).mpr hk2
  have hchoose_ge :
      (7 / 8 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) ≤ (A.choose (r - 1) : ℝ) := by
    have hdesc : ((A - r : ℕ) : ℝ) ^ (r - 1) ≤ (A.descFactorial (r - 1) : ℝ) := by
      have hnat : (A - r) ^ (r - 1) ≤ A.descFactorial (r - 1) := by
        rw [Nat.descFactorial_eq_prod_range,
          show (A - r) ^ (r - 1) = ∏ _j ∈ range (r - 1), (A - r) by rw [prod_const, card_range]]
        exact Finset.prod_le_prod fun j hj => by have := mem_range.mp hj; omega
      exact_mod_cast hnat
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_le : 1 / (8 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hsub_ge : (1 - 1 / (8 * (r : ℝ))) * (A : ℝ) ≤ ((A - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by nlinarith : r ≤ A)]
      have h1 : (r : ℝ) ≤ (1 / (8 * (r : ℝ))) * (A : ℝ) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        have : (8 : ℝ) * (r : ℝ) ^ 2 ≤ (A : ℝ) := by exact_mod_cast hA_ge1
        nlinarith
      linarith
    have hbern : (7 / 8 : ℝ) ≤ (1 - 1 / (8 * (r : ℝ))) ^ (r - 1) := by
      have h1 := one_add_mul_le_pow (a := -(1 / (8 * (r : ℝ)))) (by linarith) (r - 1)
      rw [show (1 : ℝ) + -(1 / (8 * (r : ℝ))) = 1 - 1 / (8 * (r : ℝ)) by ring] at h1
      have h2 : ((r - 1 : ℕ) : ℝ) / (8 * (r : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
        linarith
      linarith [show (1 : ℝ) + ((r - 1 : ℕ) : ℝ) * -(1 / (8 * (r : ℝ))) =
          1 - ((r - 1 : ℕ) : ℝ) / (8 * (r : ℝ)) by ring]
    have hch_eq : (A.choose (r - 1) : ℝ) * ((r - 1).factorial : ℝ) =
        (A.descFactorial (r - 1) : ℝ) := by
      have := Nat.descFactorial_eq_factorial_mul_choose A (r - 1)
      exact_mod_cast (mul_comm _ _).trans this.symm
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (r - 1))), hch_eq]
    calc
      (7 / 8 : ℝ) * (A : ℝ) ^ (r - 1)
          ≤ ((1 - 1 / (8 * (r : ℝ))) * (A : ℝ)) ^ (r - 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hbern (by positivity)
      _ ≤ ((A - r : ℕ) : ℝ) ^ (r - 1) :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hsub_ge (r - 1)
      _ ≤ (A.descFactorial (r - 1) : ℝ) := hdesc
  have hD_le_frac : (D : ℝ) ≤ (1 / 8 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (r - 1)))]
    have hA_pow : (A : ℝ) ≤ (A : ℝ) ^ (r - 1) := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ A)
      simpa using pow_le_pow_right₀ hA1 (by omega : 1 ≤ r - 1)
    have : (8 : ℝ) * (D : ℝ) * ((r - 1).factorial : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge2
    linarith
  have hD_le_ch : D ≤ A.choose (r - 1) := by
    have h1 : (D : ℝ) ≤ (A.choose (r - 1) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) := by positivity
      linarith [show (7 / 8 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) =
        (7 / 8 : ℝ) * ((A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) by ring,
        show (1 / 8 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) =
        (1 / 8 : ℝ) * ((A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) by ring]
    exact_mod_cast h1
  have hsub_ge : (3 / 4 : ℝ) * (k : ℝ) ^ (r - 1) /
      (((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) ≤
      ((A.choose (r - 1) - D : ℕ) : ℝ) := by
    rw [Nat.cast_sub hD_le_ch]
    have hpow_k : (k : ℝ) ^ (r - 1) / ((r * D + 1 : ℕ) : ℝ) ^ (r - 1) ≤ (A : ℝ) ^ (r - 1) := by
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) hA_real (r - 1)
    have h1 : (3 / 4 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) ≤
        (A.choose (r - 1) : ℝ) - (D : ℝ) := by
      linarith [show (7 / 8 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) -
        (1 / 8 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) =
        (3 / 4 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) by ring]
    calc
      (3 / 4 : ℝ) * (k : ℝ) ^ (r - 1) /
          (((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1))
          = (3 / 4 : ℝ) * ((k : ℝ) ^ (r - 1) / ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) /
            ((r - 1).factorial : ℝ) := by ring
      _ ≤ (3 / 4 : ℝ) * (A : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) := by gcongr
      _ ≤ (A.choose (r - 1) : ℝ) - (D : ℝ) := h1
  have hfacD : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by exact_mod_cast Nat.factorial_le_pow D
  rw [show (3 / 4 : ℝ) / ((D : ℝ) * ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) *
      (k : ℝ) ^ (r - 1) = ((3 / 4 : ℝ) * (k : ℝ) ^ (r - 1) /
      (((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1))) / (D : ℝ) by ring, div_pow]
  have hpow_sub := pow_le_pow_left₀ (by positivity) hsub_ge D
  exact (div_le_div_of_nonneg_right hpow_sub (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos D)) hfacD)

private lemma prod_Ico_ge_pow_div_exp {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ n / (n : ℝ) ^ (m + 1) ≤ ∏ k ∈ Ico m n, (k : ℝ) := by
  have hfac_eq : ∀ N : ℕ, 1 ≤ N → (∏ k ∈ Ico 1 N, (k : ℝ)) = ((N - 1).factorial : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [prod_Ico_succ_top hj, ih, Nat.add_sub_cancel]
      have hmul : (j - 1).factorial * j = j.factorial := by
        rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
      exact_mod_cast hmul
  have hsplit : ((m - 1).factorial : ℝ) * (∏ k ∈ Ico m n, (k : ℝ)) = ((n - 1).factorial : ℝ) := by
    rw [← hfac_eq m hm1, ← hfac_eq n (hm1.trans hmn)]
    exact Finset.prod_Ico_consecutive (fun k => (k : ℝ)) hm1 hmn
  have hprod_eq : ∏ k ∈ Ico m n, (k : ℝ) = ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]
    exact hsplit
  have hm_fac : ((m - 1).factorial : ℝ) ≤ (n : ℝ) ^ m := by
    exact_mod_cast ((Nat.factorial_le (Nat.sub_le m 1)).trans (Nat.factorial_le_pow m)).trans
      (Nat.pow_le_pow_left hmn m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_fac : ((n : ℝ) / Real.exp 1) ^ n / (n : ℝ) ≤ ((n - 1).factorial : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hmul : ((n - 1).factorial : ℝ) * (n : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans (Nat.mul_factorial_pred (by omega))
    rw [hmul]; exact pow_div_exp_le_factorial n
  rw [hprod_eq]
  calc
    ((n : ℝ) / Real.exp 1) ^ n / (n : ℝ) ^ (m + 1)
        = (((n : ℝ) / Real.exp 1) ^ n / (n : ℝ)) / (n : ℝ) ^ m := by
      rw [pow_succ, div_div, mul_comm ((n : ℝ) ^ m)]
    _ ≤ ((n - 1).factorial : ℝ) / (n : ℝ) ^ m :=
      div_le_div_of_nonneg_right hn_fac (by positivity)
    _ ≤ ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.factorial_pos _)) hm_fac

/-! ### Path graph witness for `(r, D) = (2, 1)` -/

private lemma thm_lower_bd_r2_D1 :
    ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type*} [DecidableEq V] (Γ : TauCeti.UniformHypergraph 2 V),
        IsUniversalFor (BoundedDegDegenerateClass 2 n 1 (2 * 1 + 1)) Γ →
        (1 / (4 * Real.exp 1 ^ 2 * ((2 - 1).factorial : ℝ) * ((2 * 1 + 1 : ℕ) : ℝ) ^ (2 - 1))) *
          (n : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((1 : ℕ) : ℝ)) ≤ (Γ.edges.card : ℝ) := by
  filter_upwards [eventually_ge_atTop 2] with n hn V _ Γ huniv
  let edgeFn : Fin (n - 1) → Finset (Fin n) := fun i =>
    {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩}
  have hedge_card : ∀ i, (edgeFn i).card = 2 := fun i =>
    card_pair fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hedge_inj : Function.Injective edgeFn := fun i j hEq => by
    have hi : (⟨i.val, by omega⟩ : Fin n) ∈ edgeFn j := hEq ▸ mem_insert_self _ _
    have hj : (⟨j.val, by omega⟩ : Fin n) ∈ edgeFn i := hEq.symm ▸ mem_insert_self _ _
    simp only [edgeFn, mem_insert, mem_singleton] at hi hj
    rcases hi with h1 | h1 <;> rcases hj with h2 | h2 <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;>
      exact Fin.ext (by dsimp at *; omega)
  let P : TauCeti.UniformHypergraph 2 (Fin n) :=
    ⟨univ.image edgeFn, fun e he => by rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hedge_card i⟩
  have hP_mem : P ∈ BoundedDegDegenerateClass 2 n 1 (2 * 1 + 1) := by
    rw [mem_boundedDegDegenerateClass_iff]
    refine ⟨isDegenerate_of_isDegenerateOrdering (ord := Equiv.refl (Fin n)) ?_, ?_⟩
    · rw [isDegenerateOrdering_def]
      intro v
      refine card_le_one.mpr fun b₁ hb₁ b₂ hb₂ => ?_
      have hchar : ∀ b ∈ backLink P (Equiv.refl (Fin n)) v,
          ∀ u : Fin n, u ∈ b ↔ u.val + 1 = v.val := by
        intro b hb u
        rcases mem_backLink_iff.mp hb with ⟨hb_link, hb_lt⟩
        rcases mem_link_iff.mp hb_link with ⟨hnv, hins⟩
        simp only [Equiv.refl_apply, Equiv.refl_symm] at hb_lt hnv hins
        rcases mem_image.mp hins with ⟨i, _, hi⟩
        have hv_mem : v ∈ edgeFn i := hi ▸ mem_insert_self _ _
        simp only [edgeFn, mem_insert, mem_singleton] at hv_mem
        have hv1 : v.val = i.val + 1 := by
          rcases hv_mem with hv0 | hv1
          · have hv_eq := congrArg Fin.val hv0; dsimp at hv_eq
            have hmem : (⟨i.val + 1, by omega⟩ : Fin n) ∈ insert v b := by
              rw [← hi]; simp [edgeFn]
            rcases mem_insert.mp hmem with hEq | hm
            · have := congrArg Fin.val hEq; dsimp at this; omega
            · have hlt := hb_lt _ hm
              have : i.val + 1 < v.val := by simpa [Fin.lt_def] using hlt
              omega
          · have := congrArg Fin.val hv1; dsimp at this; exact this
        have herase := congrArg (fun s => s.erase v) hi
        rw [erase_insert hnv] at herase
        rw [← herase]
        simp only [edgeFn, mem_erase, mem_insert, mem_singleton, Fin.ext_iff]
        omega
      ext u; rw [hchar b₁ hb₁ u, hchar b₂ hb₂ u]
    · intro v
      rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
      have hsub : P.edges.filter (v ∈ ·) ⊆
          ((univ.filter fun i : Fin (n - 1) => i.val = v.val) ∪
            (univ.filter fun i : Fin (n - 1) => i.val + 1 = v.val)).image edgeFn := fun e he => by
        rcases mem_filter.mp he with ⟨heP, hv_mem⟩
        rcases mem_image.mp heP with ⟨i, _, rfl⟩
        simp only [edgeFn, mem_insert, mem_singleton] at hv_mem
        refine mem_image.mpr ⟨i, ?_, rfl⟩
        rcases hv_mem with h | h
        · have := congrArg Fin.val h; dsimp at this
          exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, this.symm⟩)
        · have := congrArg Fin.val h; dsimp at this
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, this.symm⟩)
      have hc1 : (univ.filter fun i : Fin (n - 1) => i.val = v.val).card ≤ 1 :=
        card_le_one.mpr fun a ha b hb =>
          Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hc2 : (univ.filter fun i : Fin (n - 1) => i.val + 1 = v.val).card ≤ 1 :=
        card_le_one.mpr fun a ha b hb =>
          Fin.ext (by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega)
      exact (card_le_card hsub).trans (card_image_le.trans ((card_union_le _ _).trans (by omega)))
  rw [isUniversalFor_def] at huniv
  rcases TauCeti.UniformHypergraph.embeds_iff.mp (huniv P hP_mem) with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
  have hle_nat : n - 1 ≤ Γ.edges.card := by
    have hcard_P : P.edges.card = n - 1 := by simp [P, card_image_of_injective _ hedge_inj]
    rw [← hcard_P, ← card_image_of_injective P.edges (Finset.image_injective hf_inj)]
    refine card_le_card fun e he => ?_
    rcases mem_image.mp he with ⟨e', he', rfl⟩
    exact hf_hom.image_mem he'
  have hle_real : (n : ℝ) - 1 ≤ (Γ.edges.card : ℝ) := by
    have : ((n - 1 : ℕ) : ℝ) ≤ (Γ.edges.card : ℝ) := Nat.cast_le.mpr hle_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  have hconst : (1 : ℝ) / (4 * Real.exp 1 ^ 2 * ((2 - 1).factorial : ℝ) *
      ((2 * 1 + 1 : ℕ) : ℝ) ^ (2 - 1)) ≤ 1 / 2 := by
    have he2 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
    have h1 : ((2 - 1).factorial : ℝ) = 1 := by norm_num
    have h2 : ((2 * 1 + 1 : ℕ) : ℝ) ^ (2 - 1) = 3 := by norm_num
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [h1, h2]; linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((1 : ℕ) : ℝ)) = (n : ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_right hconst (by positivity)).trans (by linarith)

/-! ### Master lower bound and main theorems -/

private theorem thm_lower_bd_master {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type*} [DecidableEq V] (Γ : TauCeti.UniformHypergraph r V),
        IsUniversalFor (BoundedDegDegenerateClass r n D (r * D + 1)) Γ →
        (1 / (4 * Real.exp 1 ^ r * ((r - 1).factorial : ℝ) *
            ((r * D + 1 : ℕ) : ℝ) ^ (r - 1))) *
          (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) ≤ (Γ.edges.card : ℝ) := by
  by_cases h21 : r = 2 ∧ D = 1
  · rcases h21 with ⟨rfl, rfl⟩
    exact thm_lower_bd_r2_D1
  · let c_master : ℝ :=
      1 / (4 * Real.exp 1 ^ r * ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1))
    let c₀ : ℝ :=
      (3 / 4 : ℝ) / ((D : ℝ) * ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1))
    have hc_master_pos : 0 < c_master := by positivity
    have hc₀_pos : 0 < c₀ := by positivity
    have hc₀_le1 : c₀ ≤ 1 := by
      dsimp [c₀]; rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have h2 : (1 : ℝ) ≤ ((r - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r - 1)
      have h3 : (1 : ℝ) ≤ ((r * D + 1 : ℕ) : ℝ) ^ (r - 1) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r * D + 1))
      have h12 : (1 : ℝ) ≤ (D : ℝ) * ((r - 1).factorial : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
      have h123 : (1 : ℝ) ≤ (D : ℝ) * ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1) :=
        one_le_mul_of_one_le_of_one_le h12 h3
      linarith
    let M₀ : ℕ := max (8 * r ^ 2 * (r * D + 1)) (8 * D * (r - 1).factorial * (r * D + 1)) + r
    rcases eventually_extra_factor_le_two_pow (r := r) hD with ⟨N_u, hN_u⟩
    obtain ⟨N_gap, hN_gap⟩ := exists_nat_gt ((2 * (D : ℝ) / c_master) ^ 2)
    filter_upwards [eventually_ge_atTop (max (max (M₀ ^ 2) N_u) (max N_gap (r + 2)))] with
      n hn V _ Γ huniv
    have hn_M0 : M₀ ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_Nu : N_u ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_gap : N_gap ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_r2 : r + 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    let m : ℕ := Nat.sqrt n
    have hm_ge : M₀ ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hn_M0)
    have hrm : r ≤ m := by omega
    have hmn : m ≤ n := Nat.sqrt_le_self n
    -- Step 1: Lower bound on s
    have hprod_le : c₀ ^ (D * (n - m)) * (∏ k ∈ Ico m n, (k : ℝ)) ^ ((r - 1) * D) ≤
        ((connectedBoundedDegenerateSet r n D).card : ℝ) := by
      have hstep : ∏ k ∈ Ico m n, (c₀ * (k : ℝ) ^ (r - 1)) ^ D ≤
          ((connectedBoundedDegenerateSet r n D).card : ℝ) :=
        (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k hk => by
          have hmk : m ≤ k := (mem_Ico.mp hk).1
          exact factor_lower_bound hr hD (by omega) (by omega)).trans
            (card_connectedBoundedDegenerateSet_ge_prod hr hD hrm hmn)
      refine le_trans ?_ hstep
      rw [prod_pow, prod_mul_distrib, prod_const, Nat.card_Ico, prod_pow, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm (n - m)]
    have hs_lower : (c₀ / Real.exp 1 ^ (r - 1)) ^ (D * n) * (n : ℝ) ^ ((r - 1) * D * n) ≤
        (n : ℝ) ^ ((m + 1) * (r - 1) * D) * ((connectedBoundedDegenerateSet r n D).card : ℝ) := by
      have hc₀_pow : c₀ ^ (D * n) ≤ c₀ ^ (D * (n - m)) :=
        pow_le_pow_of_le_one hc₀_pos.le hc₀_le1 (Nat.mul_le_mul_left D (Nat.sub_le n m))
      have hpow_k := pow_le_pow_left₀ (by positivity)
        (prod_Ico_ge_pow_div_exp (by omega : 1 ≤ m) hmn) ((r - 1) * D)
      have hcomb := (mul_le_mul hc₀_pow hpow_k (by positivity) (by positivity)).trans hprod_le
      have heq_lhs : c₀ ^ (D * n) *
          (((n : ℝ) / Real.exp 1) ^ n / (n : ℝ) ^ (m + 1)) ^ ((r - 1) * D) =
          (c₀ / Real.exp 1 ^ (r - 1)) ^ (D * n) * (n : ℝ) ^ ((r - 1) * D * n) /
            (n : ℝ) ^ ((m + 1) * (r - 1) * D) := by
        rw [div_pow (a := ((n : ℝ) / Real.exp 1) ^ n), div_pow (a := c₀),
          ← pow_mul, ← pow_mul, ← pow_mul, div_pow (a := (n : ℝ))]
        have h1 : n * ((r - 1) * D) = (r - 1) * D * n := by ring
        have h2 : (r - 1) * (D * n) = (r - 1) * D * n := by ring
        have h3 : (m + 1) * ((r - 1) * D) = (m + 1) * (r - 1) * D := by ring
        rw [h1, h2, h3]; ring
      rw [heq_lhs, div_le_iff₀ (by positivity)] at hcomb
      linarith
    -- Step 2: Upper bound on s with M = max Γ.edges.card (2 * D * n)
    let M : ℕ := max Γ.edges.card (2 * D * n)
    have hs_upper : ((connectedBoundedDegenerateSet r n D).card : ℝ) ≤
        ((D * n : ℕ) : ℝ) * (Real.exp 1 * (M : ℝ) / ((D * n : ℕ) : ℝ)) ^ (D * n) *
          (n : ℝ) ^ n := by
      have hsum : ∑ q ∈ Icc 1 (D * n), (Γ.edges.card).choose q ≤ (D * n) * M.choose (D * n) := by
        calc
          ∑ q ∈ Icc 1 (D * n), (Γ.edges.card).choose q
              ≤ ∑ _q ∈ Icc 1 (D * n), M.choose (D * n) := sum_le_sum fun q hq =>
            (Nat.choose_le_choose q (le_max_left _ _)).trans
              (choose_le_choose_of_le_half (mem_Icc.mp hq).2
                (by rw [← mul_assoc]; exact le_max_right _ _))
          _ = (D * n) * M.choose (D * n) := by simp
      have hnat : (connectedBoundedDegenerateSet r n D).card ≤ (D * n) * M.choose (D * n) * n ^ n :=
        (card_connectedBoundedDegenerateSet_le_of_universal hr (by omega) huniv).trans
          (Nat.mul_le_mul hsum (Nat.factorial_le_pow n))
      have hcast : ((connectedBoundedDegenerateSet r n D).card : ℝ) ≤
          ((D * n : ℕ) : ℝ) * (M.choose (D * n) : ℝ) * (n : ℝ) ^ n := by exact_mod_cast hnat
      have hch := choose_upper_bound (n := M) (k := D * n) (by nlinarith)
      exact hcast.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _)) (by positivity))
    -- Step 3: Combine and take (D * n)-th root
    have hM_ge : c_master * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) ≤ (M : ℝ) := by
      have hpow_le : ((c₀ / Real.exp 1 ^ (r - 1)) * (n : ℝ) ^ (r - 1)) ^ (D * n) ≤
          (2 * Real.exp 1 * (M : ℝ) / ((D * n : ℕ) : ℝ) * (n : ℝ) ^ (1 / (D : ℝ))) ^ (D * n) := by
        have hrhs_n : ((n : ℝ) ^ (1 / (D : ℝ))) ^ (D * n) = (n : ℝ) ^ n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            show (1 / (D : ℝ)) * ((D * n : ℕ) : ℝ) = (n : ℝ) by push_cast; field_simp [hD_pos.ne'],
            Real.rpow_natCast]
        rw [mul_pow, ← pow_mul, mul_pow, hrhs_n, show (r - 1) * (D * n) = (r - 1) * D * n by ring]
        calc
          (c₀ / Real.exp 1 ^ (r - 1)) ^ (D * n) * (n : ℝ) ^ ((r - 1) * D * n)
              ≤ (n : ℝ) ^ ((m + 1) * (r - 1) * D) *
                (((D * n : ℕ) : ℝ) * (Real.exp 1 * (M : ℝ) / ((D * n : ℕ) : ℝ)) ^ (D * n) *
                  (n : ℝ) ^ n) :=
            hs_lower.trans (mul_le_mul_of_nonneg_left hs_upper (by positivity))
          _ = ((n : ℝ) ^ ((m + 1) * (r - 1) * D) * ((D * n : ℕ) : ℝ)) *
                ((Real.exp 1 * (M : ℝ) / ((D * n : ℕ) : ℝ)) ^ (D * n) * (n : ℝ) ^ n) := by ring
          _ ≤ (2 : ℝ) ^ (D * n) *
                ((Real.exp 1 * (M : ℝ) / ((D * n : ℕ) : ℝ)) ^ (D * n) * (n : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right (hN_u n hn_Nu) (by positivity)
          _ = (2 * Real.exp 1 * (M : ℝ) / ((D * n : ℕ) : ℝ)) ^ (D * n) * (n : ℝ) ^ n := by
            rw [← mul_assoc, ← mul_pow]; congr 2; ring
      have hroot := le_of_pow_le_pow_left₀ (by nlinarith : D * n ≠ 0) (by positivity) hpow_le
      have hDn_ne : ((D * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
      have hnr_pos : 0 < (n : ℝ) ^ (1 / (D : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      have hmul := mul_le_mul_of_nonneg_right hroot
        (show 0 ≤ ((D * n : ℕ) : ℝ) / (2 * Real.exp 1 * (n : ℝ) ^ (1 / (D : ℝ))) by positivity)
      have hrhs_simp : 2 * Real.exp 1 * (M : ℝ) / ((D * n : ℕ) : ℝ) * (n : ℝ) ^ (1 / (D : ℝ)) *
          (((D * n : ℕ) : ℝ) / (2 * Real.exp 1 * (n : ℝ) ^ (1 / (D : ℝ)))) = (M : ℝ) := by
        field_simp [hDn_ne, (Real.exp_pos 1).ne', hnr_pos.ne']
      rw [hrhs_simp] at hmul
      have hrpow_eq : (n : ℝ) ^ (r - 1) * (n : ℝ) / (n : ℝ) ^ (1 / (D : ℝ)) =
          (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), ← Real.rpow_natCast,
          ← Real.rpow_sub hn_pos]
      have hlhs_eq : (c₀ / Real.exp 1 ^ (r - 1)) * (n : ℝ) ^ (r - 1) *
          (((D * n : ℕ) : ℝ) / (2 * Real.exp 1 * (n : ℝ) ^ (1 / (D : ℝ)))) =
          (3 / 8 : ℝ) / (Real.exp 1 ^ r * ((r - 1).factorial : ℝ) *
            ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
        rw [← hrpow_eq, show Real.exp 1 ^ r = Real.exp 1 ^ (r - 1) * Real.exp 1 by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]]
        dsimp [c₀]; push_cast
        have hfac_ne : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow_ne : (((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) ≠ 0 := by positivity
        have her_ne : Real.exp 1 ^ (r - 1) ≠ 0 := by positivity
        field_simp [hD_pos.ne', hfac_ne, hpow_ne, (Real.exp_pos 1).ne', her_ne, hnr_pos.ne']
        ring
      rw [hlhs_eq] at hmul
      have h14_38 : c_master ≤ (3 / 8 : ℝ) / (Real.exp 1 ^ r * ((r - 1).factorial : ℝ) *
          ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) := by
        dsimp [c_master]
        rw [show (1 : ℝ) / (4 * Real.exp 1 ^ r * ((r - 1).factorial : ℝ) *
            ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) = (1 / 4 : ℝ) / (Real.exp 1 ^ r *
            ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact (mul_le_mul_of_nonneg_right h14_38 (by positivity)).trans hmul
    -- Step 4: Since (r, D) ≠ (2, 1), 2 * D * n < c_master * n^(r - 1/D), hence M = Γ.edges.card
    have h2Dn_lt : ((2 * D * n : ℕ) : ℝ) < c_master * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
      have hexp_ge : (3 / 2 : ℝ) ≤ (r : ℝ) - 1 / (D : ℝ) := by
        by_cases hr2 : r = 2
        · have h1 : 1 / (D : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ D))
          rw [hr2]; push_cast; linarith
        · have h1 : 1 / (D : ℝ) ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast hD)
          have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 3 ≤ r)
          linarith
      have hrpow_ge : (n : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
        rw [show (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hn_pos, Real.rpow_one]]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_ge
      have hsqrt_gt : 2 * (D : ℝ) / c_master < Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (D : ℝ) / c_master)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hN_gap (by exact_mod_cast hn_gap))
      have hmul : 2 * (D : ℝ) < c_master * Real.sqrt (n : ℝ) := by
        rw [div_lt_iff₀ hc_master_pos] at hsqrt_gt; linarith
      have h1 : ((2 * D * n : ℕ) : ℝ) < c_master * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        push_cast; nlinarith
      exact h1.trans_le (mul_le_mul_of_nonneg_left hrpow_ge hc_master_pos.le)
    rw [show (M : ℝ) = max (Γ.edges.card : ℝ) ((2 * D * n : ℕ) : ℝ) from Nat.cast_max _ _] at hM_ge
    exact (le_max_iff.mp hM_ge).elim id fun hbad => by linarith

/-- Literal lower bound for graphs (`r = 2`) and all `D ≥ 1`. -/
theorem thm_lower_bd_two {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type*} [DecidableEq V] (Γ : TauCeti.UniformHypergraph 2 V),
        IsUniversalFor (BoundedDegDegenerateClass 2 n D (2 * D + 1)) Γ →
        (1 / (100 * (2 : ℝ) ^ 2 * (D : ℝ))) * (n : ℝ) ^ ((2 : ℝ) - 1 / (D : ℝ)) ≤
          (Γ.edges.card : ℝ) := by
  filter_upwards [thm_lower_bd_master (r := 2) (by omega) hD] with n hn V _ Γ huniv
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he2_lt : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hden : 4 * Real.exp 1 ^ 2 * ((2 - 1).factorial : ℝ) * ((2 * D + 1 : ℕ) : ℝ) ^ (2 - 1) ≤
      100 * (2 : ℝ) ^ 2 * (D : ℝ) := by
    have h1 : ((2 - 1).factorial : ℝ) = 1 := by norm_num
    have h2 : ((2 * D + 1 : ℕ) : ℝ) ^ (2 - 1) = 2 * (D : ℝ) + 1 := by push_cast; ring
    rw [h1, h2]; nlinarith
  exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hden)
    (by positivity)).trans (hn Γ huniv)

/-- Repaired lower bound for all `r ≥ 2` and `D ≥ 1`: every universal `r`-uniform hypergraph for
the bounded-degree `D`-degenerate class on `n` vertices has at least
`(1 / (100 * (r^2 * D)^r)) * n^(r - 1/D)` edges for sufficiently large `n`. -/
theorem thm_lower_bd_repaired {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type*} [DecidableEq V] (Γ : TauCeti.UniformHypergraph r V),
        IsUniversalFor (BoundedDegDegenerateClass r n D (r * D + 1)) Γ →
        (1 / (100 * ((r : ℝ) ^ 2 * (D : ℝ)) ^ r)) * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) ≤
          (Γ.edges.card : ℝ) := by
  filter_upwards [thm_lower_bd_master hr hD] with n hn V _ Γ huniv
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hfac := factorial_le_exp_mul_self_mul_pow (by omega : 1 ≤ r - 1)
  have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 * (D : ℝ) := by
    have : r - 1 ≤ r ^ 2 * D := (by omega : r - 1 ≤ r).trans
      ((Nat.le_self_pow (by omega) r).trans (Nat.le_mul_of_pos_right _ hD))
    exact_mod_cast this
  have hprod_le : ((r - 1 : ℕ) : ℝ) * ((r * D + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 * (D : ℝ) := by
    have hnat : (r - 1) * (r * D + 1) ≤ r ^ 2 * D := by
      have h1 : 1 ≤ r := by omega
      zify [h1]; nlinarith
    simpa [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
  have he_r : Real.exp 1 ^ r = Real.exp 1 * Real.exp 1 ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hden : 4 * Real.exp 1 ^ r * ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1) ≤
      100 * ((r : ℝ) ^ 2 * (D : ℝ)) ^ r := by
    calc 4 * Real.exp 1 ^ r * ((r - 1).factorial : ℝ) * ((r * D + 1 : ℕ) : ℝ) ^ (r - 1)
        ≤ 4 * Real.exp 1 ^ r *
            (Real.exp 1 * ((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) / Real.exp 1) ^ (r - 1)) *
            ((r * D + 1 : ℕ) : ℝ) ^ (r - 1) := by gcongr
      _ = 4 * Real.exp 1 ^ 2 * ((r - 1 : ℕ) : ℝ) *
            (((r - 1 : ℕ) : ℝ) * ((r * D + 1 : ℕ) : ℝ)) ^ (r - 1) := by
          rw [he_r, div_pow, mul_pow]
          have : Real.exp 1 ^ (r - 1) ≠ 0 := by positivity
          field_simp
      _ ≤ 100 * ((r : ℝ) ^ 2 * (D : ℝ)) * ((r : ℝ) ^ 2 * (D : ℝ)) ^ (r - 1) := by
          have h4e : 4 * Real.exp 1 ^ 2 ≤ 100 := by nlinarith [Real.exp_pos 1]
          exact mul_le_mul (mul_le_mul h4e hr1_le (by positivity) (by norm_num))
            (pow_le_pow_left₀ (by positivity) hprod_le (r - 1)) (by positivity) (by positivity)
      _ = 100 * ((r : ℝ) ^ 2 * (D : ℝ)) ^ r := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
  exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hden)
    (by positivity)).trans (hn Γ huniv)

end Papers.arxiv_2511_23341
