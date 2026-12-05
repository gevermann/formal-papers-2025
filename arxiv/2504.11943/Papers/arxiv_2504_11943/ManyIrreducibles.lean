module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2504_11943.CycleSemiring

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Instances with Many Irreducible Solutions and Factorizations

Formalization of Appendix B and Section 1 of
`2026-01-07_div_R1.tex`.

## Main declarations

- `CycleSum.divisorPartitionCount`, `CycleSum.divisorPartitionCount_def`,
  `CycleSum.mem_solutions_cycle_nsmul_iff`, `CycleSum.solCount_cycle_nsmul`,
  `CycleSum.divisorPartitionCount_ge_rpow_div_pow`,
  `CycleSum.divisorPartitionCount_le_two_pow_mul_rpow`,
  `CycleSum.eventually_log_divisorPartitionCount_bounds`,
  `CycleSum.eventually_kthPrimorial_not_beo_one_add_lower_bound`,
  `CycleSum.not_eventually_beo_one_add_lower_bound`,
  `CycleSum.divisorPartitionCount_kthPrimorial_ge`,
  `CycleSum.eventually_kthPrimorial_divisorPartitionCount_ge`,
  `CycleSum.frequently_pow_lt_divisorPartitionCount`
- `CycleSum.kthPrimorial`, `CycleSum.kthPrimorial_def`, `CycleSum.kthPrimorial_zero`,
  `CycleSum.kthPrimorial_succ`, `CycleSum.kthPrimorial_pos`, `CycleSum.squarefree_kthPrimorial`,
  `CycleSum.card_divisors_kthPrimorial`, `CycleSum.strictMono_kthPrimorial`,
  `CycleSum.eventually_log_kthPrimorial_bounds`
- `CycleSum.irredSolCount`, `CycleSum.irredSolCount_def`, `CycleSum.irredSolCount_le_solCount`,
  `CycleSum.eventually_kthPrimorial_irredSolCount_ge`,
  `CycleSum.eventually_kthPrimorial_factCount_ge`,
  `CycleSum.frequently_exists_size_sq_factCount_ge`,
  `CycleSum.frequently_exists_instance_size_sq_solCount_ge`

## Source correspondence

- Section 1 (`lines 259-263`, `350-351`):
  `CycleSum.frequently_exists_size_sq_factCount_ge`,
  `CycleSum.frequently_exists_instance_size_sq_solCount_ge`.
- Appendix B (`lines 1212-1228`):
  `CycleSum.divisorPartitionCount`, `CycleSum.mem_solutions_cycle_nsmul_iff`,
  `CycleSum.solCount_cycle_nsmul`, `CycleSum.divisorPartitionCount_ge_rpow_div_pow`,
  `CycleSum.divisorPartitionCount_le_two_pow_mul_rpow`,
  `CycleSum.eventually_log_divisorPartitionCount_bounds`,
  `CycleSum.frequently_pow_lt_divisorPartitionCount`.
- Appendix B (`lines 1229-1253`):
  `CycleSum.kthPrimorial`, `CycleSum.card_divisors_kthPrimorial`,
  `CycleSum.eventually_log_kthPrimorial_bounds`, `CycleSum.divisorPartitionCount_kthPrimorial_ge`,
  `CycleSum.eventually_kthPrimorial_divisorPartitionCount_ge`.
- Appendix B (`lines 1255-1293`):
  `CycleSum.irredSolCount`, `CycleSum.eventually_kthPrimorial_irredSolCount_ge`,
  `CycleSum.eventually_kthPrimorial_factCount_ge`.

## Formalization Notes

- **Appendix B (`lines 1213-1215`)**: the lower bound in Eq. (11) prints
  $(1 + \varepsilon)(\mathrm{div}(n)/2 - 1)\ln n \le \ln f(n)$ instead of the
  Bowman--Erd\H{o}s--Odlyzko $(1 - \varepsilon)$ factor; this fails for all sufficiently large
  composites and primorials (`eventually_kthPrimorial_not_beo_one_add_lower_bound`,
  `not_eventually_beo_one_add_lower_bound`), while the $(1 - \varepsilon)$ lower bound and
  $(1 + \varepsilon)$ upper bound hold for all sufficiently large $n$
  (`eventually_log_divisorPartitionCount_bounds`).
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

open Filter
open scoped Topology

namespace CycleSum

private lemma coeff_sum {α : Type*} (s : Finset α) (f : α → CycleSum) (l : ℕ) :
    (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma support_sum_subset {α : Type*} (s : Finset α) (f : α → CycleSum) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i ↦ (f i).support) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    intro l hl; rw [Finset.sum_insert ha, support_add, Finset.mem_union] at hl
    rw [Finset.biUnion_insert, Finset.mem_union]; exact hl.imp id (fun h ↦ ih h)

private lemma le_coeff_mul_of_lcm {U V : CycleSum} {a b l : ℕ}
    (ha : a ∈ U.support) (hb : b ∈ V.support) (hl : Nat.lcm a b = l) :
    Nat.gcd a b * U.coeff a * V.coeff b ≤ (U * V).coeff l := by
  rw [coeff_mul_gcd]
  calc Nat.gcd a b * U.coeff a * V.coeff b
      = if Nat.lcm a b = l then Nat.gcd a b * U.coeff a * V.coeff b else 0 := by simp [hl]
    _ ≤ ∑ y ∈ V.support, if Nat.lcm a y = l then Nat.gcd a y * U.coeff a * V.coeff y else 0 :=
        Finset.single_le_sum (f := fun y ↦
          if Nat.lcm a y = l then Nat.gcd a y * U.coeff a * V.coeff y else 0)
          (fun _ _ ↦ Nat.zero_le _) hb
    _ ≤ ∑ x ∈ U.support, ∑ y ∈ V.support,
        if Nat.lcm x y = l then Nat.gcd x y * U.coeff x * V.coeff y else 0 :=
        Finset.single_le_sum (f := fun x ↦ ∑ y ∈ V.support,
          if Nat.lcm x y = l then Nat.gcd x y * U.coeff x * V.coeff y else 0)
          (fun _ _ ↦ Nat.zero_le _) ha

/-! ### Divisor Partitions and Solutions of `(C_n, n C_n)` -/

/-- Number $f(n)$ of partitions of $n$ whose parts all divide $n$. -/
noncomputable def divisorPartitionCount (n : ℕ) : ℕ :=
  restrictedPartitionCount n n.divisors

/-- Explicit definition of `divisorPartitionCount`. -/
theorem divisorPartitionCount_def (n : ℕ) :
    divisorPartitionCount n = restrictedPartitionCount n n.divisors := rfl

private lemma cycle_mul_eq_size_smul_cycle {n : ℕ} (hn : 1 ≤ n) {X : CycleSum}
    (hsupp : X.support ⊆ n.divisors) : cycle n * X = X.size • cycle n := by
  have hn0 : 0 < n := hn; apply ext_coeff; intro l _
  rw [coeff_mul_gcd, coeff_nsmul, coeff_cycle, support_cycle]
  simp only [hn0.ne', ↓reduceIte, Finset.sum_singleton, coeff_cycle_self hn0, mul_one]
  have hterm : ∀ x ∈ X.support, (if Nat.lcm n x = l then Nat.gcd n x * X.coeff x else 0) =
      if n = l then x * X.coeff x else 0 := fun x hx ↦ by
    have hxdvd := Nat.dvd_of_mem_divisors (hsupp hx)
    rw [Nat.lcm_eq_left hxdvd, Nat.gcd_eq_right hxdvd]
  rw [Finset.sum_congr rfl hterm]; by_cases hnl : n = l
  · subst hnl; simp [hn0.ne', size_def]
  · simp [hnl, Ne.symm hnl]

/-- Exact characterization of solutions to $C_n X = n C_n$ for $n \ge 1$:
$X \in \mathrm{sol}(C_n, n C_n)$ if and only if $|X| = n$ and $L(X) \subseteq \mathrm{div}(n)$. -/
theorem mem_solutions_cycle_nsmul_iff {n : ℕ} (hn : 1 ≤ n) {X : CycleSum} :
    X ∈ solutions (cycle n) (n • cycle n) ↔ X.size = n ∧ X.support ⊆ n.divisors := by
  have hn0 : n ≠ 0 := by omega
  have hne : cycle n ≠ 0 := cycle_ne_zero hn; rw [mem_solutions_iff hne]; constructor
  · intro hmul
    have hsub := solutions_subset_restrictedCycles hne ((mem_solutions_iff hne).mpr hmul)
    rw [mem_restrictedCycles] at hsub
    have hsz_div : (n • cycle n).size / (cycle n).size = n := by
      rw [map_nsmul, smul_eq_mul, size_cycle, Nat.mul_div_cancel _ hn]
    have hsupp_eq : divisorsFinset (n • cycle n).support = n.divisors := by
      rw [support_nsmul, support_cycle]; simp only [hn0, ↓reduceIte]
      ext d; simp [mem_divisorsFinset, Nat.mem_divisors, hn0]
    rwa [hsz_div, hsupp_eq] at hsub
  · rintro ⟨hsz, hsupp⟩; rw [cycle_mul_eq_size_smul_cycle hn hsupp, hsz]

/-- Exact solution count $\#\mathrm{sol}(C_n, n C_n) = f(n)$ for $n \ge 1$. -/
theorem solCount_cycle_nsmul {n : ℕ} (hn : 1 ≤ n) :
    solCount (cycle n) (n • cycle n) = divisorPartitionCount n := by
  rw [solCount_def, divisorPartitionCount_def]
  change (solutions (cycle n) (n • cycle n)).card = (restrictedCycles n n.divisors).card
  congr 1; ext X; rw [mem_solutions_cycle_nsmul_iff hn, mem_restrictedCycles]

/-! ### Primorials and Asymptotic Bounds -/

/-- The $k$th primorial number $p_1 p_2 \cdots p_k$, defined as the product of the first `k`
primes `Nat.nth Nat.Prime i` for `i < k`. -/
noncomputable def kthPrimorial (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- Explicit definition of `kthPrimorial`. -/
theorem kthPrimorial_def (k : ℕ) :
    kthPrimorial k = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := rfl

/-- The `0`th primorial is `1`. -/
@[simp] theorem kthPrimorial_zero : kthPrimorial 0 = 1 := by simp [kthPrimorial_def]

/-- Recurrence for `kthPrimorial (k + 1)`. -/
theorem kthPrimorial_succ (k : ℕ) :
    kthPrimorial (k + 1) = kthPrimorial k * Nat.nth Nat.Prime k := by
  rw [kthPrimorial_def, kthPrimorial_def, Finset.prod_range_succ]

/-- Every primorial `kthPrimorial k` is positive. -/
theorem kthPrimorial_pos (k : ℕ) : 0 < kthPrimorial k := by
  rw [kthPrimorial_def]; exact Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos

private lemma coprime_kthPrimorial_nth_prime (k : ℕ) :
    Nat.Coprime (kthPrimorial k) (Nat.nth Nat.Prime k) := by
  have hp := Nat.prime_nth_prime k; rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hdvd : ∀ j : ℕ, Nat.nth Nat.Prime k ∣ kthPrimorial j → k < j := fun j hj ↦ by
    induction j with
    | zero => simp only [kthPrimorial_zero, Nat.dvd_one] at hj; exact False.elim (hp.ne_one hj)
    | succ j ih =>
      rw [kthPrimorial_succ, hp.dvd_mul] at hj; rcases hj with hj | hkj
      · exact Nat.lt_succ_of_lt (ih hj)
      · have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime j)).mp hkj
        rw [(Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq]
        exact Nat.lt_succ_self j
  exact fun h ↦ (hdvd k h).false

/-- Every primorial `kthPrimorial k` is squarefree. -/
theorem squarefree_kthPrimorial (k : ℕ) : Squarefree (kthPrimorial k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kthPrimorial_succ]; exact (Nat.squarefree_mul (coprime_kthPrimorial_nth_prime k)).mpr
      ⟨ih, (Nat.prime_nth_prime k).squarefree⟩

/-- The `k`th primorial has exactly $2^k$ divisors. -/
theorem card_divisors_kthPrimorial (k : ℕ) : (kthPrimorial k).divisors.card = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kthPrimorial_succ]; have hp := Nat.prime_nth_prime k; have hm := kthPrimorial_pos k
    have hcop := coprime_kthPrimorial_nth_prime k
    have hdiv : (kthPrimorial k * Nat.nth Nat.Prime k).divisors =
        (kthPrimorial k).divisors ∪ (kthPrimorial k).divisors.map
          ⟨(Nat.nth Nat.Prime k * ·), mul_right_injective₀ hp.ne_zero⟩ := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hd, _⟩; by_cases hpd : Nat.nth Nat.Prime k ∣ d
        · obtain ⟨e, rfl⟩ := hpd; rw [mul_comm (kthPrimorial k)] at hd
          exact Or.inr ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hm.ne'⟩, rfl⟩
        · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd, hm.ne'⟩
      · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
        · exact ⟨hd.trans (dvd_mul_right _ _), mul_ne_zero hm.ne' hp.ne_zero⟩
        · exact ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul he dvd_rfl, mul_ne_zero hm.ne' hp.ne_zero⟩
    rw [hdiv, Finset.card_union_of_disjoint]
    · rw [Finset.card_map, ih, pow_succ', two_mul]
    · rw [Finset.disjoint_left]; intro d hd hmap; obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hmap
      have hg := Nat.dvd_gcd ((dvd_mul_right _ e).trans (Nat.dvd_of_mem_divisors hd)) (dvd_refl _)
      rw [hcop.gcd_eq_one] at hg; exact hp.not_dvd_one hg

/-- `kthPrimorial` is strictly increasing. -/
theorem strictMono_kthPrimorial : StrictMono kthPrimorial :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [kthPrimorial_succ]
    exact lt_mul_of_one_lt_right (kthPrimorial_pos k) (Nat.prime_nth_prime k).one_lt

private lemma one_le_log_of_exp_one_le {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h; have hexp := Real.exp_pos (1 / 2 : ℝ)
    have hmul := mul_le_mul_of_nonneg_left h hexp.le; rw [mul_inv_cancel₀ hexp.ne'] at hmul
    linarith
  calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
    _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul h1 h1 (Real.exp_pos _).le (by norm_num)
    _ = 4 := by norm_num

private lemma log_two_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]

private lemma div_log_le_div_log {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hlog_a : 1 ≤ Real.log a := one_le_log_of_exp_one_le ha
  set c : ℝ := b / a; have hc_ge1 : 1 ≤ c := (one_le_div ha_pos).mpr hab
  have hc_pos : 0 < c := by linarith
  have hbc : b = a * c := (mul_div_cancel₀ b ha_pos.ne').symm
  have hlog_bc : Real.log b = Real.log a + Real.log c := by
    rw [hbc, Real.log_mul ha_pos.ne' hc_pos.ne']
  have hmul : c - 1 ≤ (c - 1) * Real.log a := le_mul_of_one_le_right (sub_nonneg.mpr hc_ge1) hlog_a
  have hlog_c := Real.log_le_sub_one_of_pos hc_pos
  have hlog_c_nn : 0 ≤ Real.log c := Real.log_nonneg hc_ge1
  rw [hlog_bc, hbc, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma log_le_two_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hy_pos : 0 < y := by linarith
  calc Real.log y = Real.log (Real.sqrt y ^ 2) := by rw [Real.sq_sqrt hy_pos.le]
    _ = 2 * Real.log (Real.sqrt y) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt y - 1) := by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)]
    _ ≤ 2 * Real.sqrt y := by linarith

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨max M 0 ^ 2, fun _ hy ↦
    (le_max_left M 0).trans <|
      (Real.sqrt_sq (le_max_right M 0)).symm.trans_le (Real.sqrt_le_sqrt hy)⟩

private lemma tendsto_id_div_log_atTop : Tendsto (fun u : ℝ ↦ u / Real.log u) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_sqrt_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  rw [le_div_iff₀ (Real.log_pos (by linarith))]
  calc (1 / 2 : ℝ) * Real.sqrt u * Real.log u
      ≤ (1 / 2 : ℝ) * Real.sqrt u * (2 * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left (log_le_two_sqrt (by linarith)) (by positivity)
    _ = u := by
        rw [show (1 / 2 : ℝ) * Real.sqrt u * (2 * Real.sqrt u) = Real.sqrt u ^ 2 by ring,
          Real.sq_sqrt (by linarith)]

private lemma tendsto_log_div_id_atTop : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul 2)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
        exact div_nonneg (Real.log_nonneg hy) (by linarith))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
        have hy_pos : 0 < y := by linarith
        calc Real.log y / y ≤ (2 * Real.sqrt y) / y :=
              div_le_div_of_nonneg_right (log_le_two_sqrt hy) hy_pos.le
          _ = 2 * (Real.sqrt y)⁻¹ := by
              nth_rw 2 [← Real.mul_self_sqrt hy_pos.le]
              field_simp [(Real.sqrt_pos.mpr hy_pos).ne'])

private lemma tendsto_const_mul_log_div_id {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ Real.log (c * u) / u) atTop (𝓝 0) := by
  have hsum : Tendsto (fun u : ℝ ↦ Real.log c * u⁻¹ + Real.log u / u) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (Real.log c)).add tendsto_log_div_id_atTop
  refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  rw [Real.log_mul hc.ne' (by linarith)]; ring

private lemma tendsto_const_mul_log_div_log_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ ((c * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) /
      Real.log (c * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1))) / ((k : ℝ) + 1)) atTop (𝓝 c) := by
  have hlog : Tendsto (fun y : ℝ ↦ Real.log y / Real.log (c * y * Real.log y)) atTop (𝓝 1) := by
    have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_mul_log_div_id hc).comp Real.tendsto_log_atTop)).inv₀ (by norm_num)
    rw [add_zero, inv_one] at hinv; refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
    have hlogy_pos : 0 < Real.log y := by linarith [one_le_log_of_exp_one_le hy]
    dsimp only [Function.comp_def]; rw [show c * y * Real.log y = y * (c * Real.log y) by ring,
      Real.log_mul hy_pos.ne' (mul_pos hc hlogy_pos).ne']; field_simp [hlogy_pos.ne']
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmul := (hlog.comp hnat).const_mul c; rw [mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k _
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  dsimp only [Function.comp_def]; field_simp [hk_pos.ne']

private lemma tendsto_nth_prime_real_atTop :
    Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by exact_mod_cast Nat.add_two_le_nth_prime k)
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))

private lemma eventually_nth_prime_ratio_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ k : ℕ in atTop,
      (1 - η) * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) ≤ (Nat.nth Nat.Prime k : ℝ) ∧
        (Nat.nth Nat.Prime k : ℝ) ≤ (1 + η) * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) := by
  have hc1 : 0 < 1 - η := sub_pos.mpr hη1; have hc2 : 0 < 1 + η := by linarith
  have hdiv_lim : Tendsto (fun k : ℕ ↦
      ((Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ)) / ((k : ℝ) + 1))
      atTop (𝓝 1) := by
    have hinv := (Nat.tendsto_primeCounting_floor_div_div_log.comp
      tendsto_nth_prime_real_atTop).inv₀ one_ne_zero
    rw [inv_one] at hinv; refine hinv.congr' ?_; filter_upwards [eventually_ge_atTop 1] with k _
    have hpc : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
      rw [Nat.primeCounting_eq_primeCounting'_succ]
      change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1; rw [Nat.count_succ]
      change Nat.primeCounting' (Nat.nth Nat.Prime k) +
        (if Nat.Prime (Nat.nth Nat.Prime k) then 1 else 0) = k + 1
      rw [Nat.primeCounting'_nth_eq k]; simp [Nat.prime_nth_prime k]
    dsimp only [Function.comp_def]; rw [Nat.floor_natCast, hpc, Nat.cast_add, Nat.cast_one, inv_div]
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hexp_a := (((tendsto_id.const_mul_atTop hc1).atTop_mul_atTop₀ Real.tendsto_log_atTop).comp
    hnat).eventually_ge_atTop (Real.exp 1)
  filter_upwards [(Metric.tendsto_nhds.mp hdiv_lim) (η / 2) (half_pos hη0),
    (Metric.tendsto_nhds.mp (tendsto_const_mul_log_div_log_div hc1)) (η / 2) (half_pos hη0),
    (Metric.tendsto_nhds.mp (tendsto_const_mul_log_div_log_div hc2)) (η / 2) (half_pos hη0),
    hexp_a, tendsto_nth_prime_real_atTop.eventually_ge_atTop (Real.exp 1)]
    with k hp h1 h2 ha hp_exp
  dsimp only [Function.comp_def, id_eq] at ha; rw [Real.dist_eq, abs_lt] at hp h1 h2
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 1) := by
    by_contra hle; push Not at hle
    have : (1 - η) * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc1.le hk_pos.le) hle
    linarith [Real.exp_pos 1]
  have hkl : 0 < ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) := mul_pos hk_pos hlogk_pos
  have hb_exp : Real.exp 1 ≤ (1 + η) * ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) :=
    ha.trans (by nlinarith)
  constructor
  · by_contra hlt; push Not at hlt
    linarith [div_le_div_of_nonneg_right (div_log_le_div_log hp_exp hlt.le) hk_pos.le]
  · by_contra hlt; push Not at hlt
    linarith [div_le_div_of_nonneg_right (div_log_le_div_log hb_exp hlt.le) hk_pos.le]

private lemma eventually_nth_prime_pred_le :
    ∀ᶠ k : ℕ in atTop, (Nat.nth Nat.Prime (k - 1) : ℝ) ≤ 2 * (k : ℝ) * Real.log k := by
  have hev := eventually_nth_prime_ratio_bounds (η := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_sub_atTop_nat 1).eventually (hev.mono fun _ h ↦ h.2)] with k hk hle
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  rw [hcast] at hle
  have hlog_pos : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  nlinarith

private lemma sum_range_log_add_one_ge (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log k - k ≤ ∑ j ∈ Finset.range k, Real.log ((j : ℝ) + 1) := by
  have hpow_le : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (k : ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hexp : ((m + 1 : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        have h1 : (m + 1 : ℝ) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
          rw [show (m + 1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 by field_simp [hm_pos.ne']; ring]
          exact Real.add_one_le_exp _
        calc ((m + 1 : ℝ) / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) h1 m
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hm_pos.ne']
      have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hsplit : ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
          (m + 1 : ℝ) * (m : ℝ) ^ m * ((m + 1 : ℝ) / (m : ℝ)) ^ m := by
        push_cast; rw [div_pow, pow_succ]; field_simp [hm_pos.ne']
      rw [hsplit, hfac, Nat.cast_add, Nat.cast_one, Real.exp_add]
      calc (m + 1 : ℝ) * (m : ℝ) ^ m * ((m + 1 : ℝ) / (m : ℝ)) ^ m
          ≤ (m + 1 : ℝ) * ((m.factorial : ℝ) * Real.exp m) * Real.exp 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left ih (by positivity)) hexp
              (by positivity) (by positivity)
        _ = (m + 1 : ℝ) * (m.factorial : ℝ) * (Real.exp m * Real.exp 1) := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hlog := Real.log_le_log (pow_pos hk_pos k) hpow_le
  rw [Real.log_pow, Real.log_mul hfac_pos.ne' (Real.exp_pos (k : ℝ)).ne', Real.log_exp] at hlog
  have hfac_prod : (k.factorial : ℝ) = ∏ j ∈ Finset.range k, ((j : ℝ) + 1) := by
    exact_mod_cast (Finset.prod_range_add_one_eq_factorial k).symm
  rw [hfac_prod, Real.log_prod] at hlog
  · linarith
  · intro j _; positivity

private lemma log_kthPrimorial_eq_sum (k : ℕ) :
    Real.log (kthPrimorial k : ℝ) = ∑ j ∈ Finset.range k, Real.log (Nat.nth Nat.Prime j : ℝ) := by
  rw [kthPrimorial_def, Nat.cast_prod, Real.log_prod]
  intro j _; exact Nat.cast_ne_zero.mpr (Nat.prime_nth_prime j).ne_zero

private lemma eventually_lower_log_kthPrimorial :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) * Real.log k ≤ Real.log (kthPrimorial k : ℝ) := by
  have hev_p := eventually_nth_prime_ratio_bounds (η := 1 / 2) (by norm_num) (by norm_num)
  have hloglog : Tendsto (fun j : ℕ ↦ Real.log (Real.log ((j : ℝ) + 1))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hev_p.and (hloglog.eventually_ge_atTop (5 + Real.log 2)))
  let J := max J₁ 3; let C : ℝ := (J : ℝ) * Real.log (J : ℝ)
  rw [eventually_atTop]; refine ⟨2 * J + ⌈C⌉₊ + 10, fun k hk ↦ ?_⟩; have hkJ : J ≤ k := by omega
  have hterm : ∀ j ∈ Finset.range k,
      Real.log ((j : ℝ) + 1) + (if k / 2 ≤ j then (5 : ℝ) else 0) -
        (if j < J then Real.log (J : ℝ) else 0) ≤ Real.log (Nat.nth Nat.Prime j : ℝ) := by
    intro j _
    have hlogp_nn : 0 ≤ Real.log (Nat.nth Nat.Prime j : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime j).one_lt.le)
    by_cases hjJ : j < J
    · have hk2_not : ¬ (k / 2 ≤ j) := by omega
      have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (j : ℝ) + 1)
        (by exact_mod_cast (by omega : j + 1 ≤ J) : (j : ℝ) + 1 ≤ (J : ℝ))
      simp [hk2_not, hjJ]; linarith
    · obtain ⟨⟨hp_lo, _⟩, hll⟩ := hJ₁ j ((le_max_left J₁ 3).trans (not_lt.mp hjJ))
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hj3 : 3 ≤ j := (le_max_right J₁ 3).trans (not_lt.mp hjJ)
      have hlogj_pos : 0 < Real.log ((j : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
      have hlog_step := Real.log_le_log (by positivity) hp_lo
      rw [show (1 - 1 / 2 : ℝ) * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) =
          2⁻¹ * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) by ring,
        Real.log_mul (mul_ne_zero (by norm_num) hj_pos.ne') hlogj_pos.ne',
        Real.log_mul (by norm_num) hj_pos.ne', Real.log_inv] at hlog_step
      simp only [hjJ, ↓reduceIte, sub_zero]; split_ifs <;> linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← log_kthPrimorial_eq_sum k, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hfive : (∑ j ∈ Finset.range k, if k / 2 ≤ j then (5 : ℝ) else 0) =
      ((k - k / 2 : ℕ) : ℝ) * 5 := by
    have hfilt : (Finset.range k).filter (fun j ↦ k / 2 ≤ j) = Finset.Ico (k / 2) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hJsum : (∑ j ∈ Finset.range k, if j < J then Real.log (J : ℝ) else 0) = C := by
    have hfilt : (Finset.range k).filter (fun j ↦ j < J) = Finset.range J := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨lt_of_lt_of_le h2 hkJ, h2⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (2 : ℝ) * k ≤ 5 * ((k - k / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (by omega : 2 * k ≤ 5 * (k - k / 2) + 2)
  have : (⌈C⌉₊ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : ⌈C⌉₊ + 2 ≤ k)
  linarith [Nat.le_ceil C, sum_range_log_add_one_ge k (by omega : 1 ≤ k)]

private lemma eventually_upper_log_kthPrimorial {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Real.log (kthPrimorial k : ℝ) ≤ (1 + ε) * (k : ℝ) * Real.log k := by
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
    (eventually_nth_prime_ratio_bounds (η := 1 / 2) (by norm_num) (by norm_num))
  let J := max J₀ 2; let C : ℝ := ∑ j ∈ Finset.range J, Real.log (Nat.nth Nat.Prime j : ℝ)
  have hratio : ∀ᶠ k : ℕ in atTop,
      Real.log (2 * (k : ℝ) * Real.log k) / Real.log k ≤ 1 + ε / 2 := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_mul_log_div_id two_pos).comp Real.tendsto_log_atTop).comp
        tendsto_natCast_atTop_atTop))
    rw [add_zero] at hlim
    filter_upwards [eventually_ge_atTop 3, (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)]
      with k hk hd
    rw [Real.dist_eq, abs_lt] at hd
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    dsimp only [Function.comp_def] at hd
    rw [show 2 * (k : ℝ) * Real.log (k : ℝ) = (k : ℝ) * (2 * Real.log (k : ℝ)) by ring,
      Real.log_mul hk_pos.ne' (mul_pos two_pos hlogk_pos).ne', add_div, div_self hlogk_pos.ne'] at *
    linarith [hd.2]
  have hev_klog : ∀ᶠ k : ℕ in atTop, C ≤ (ε / 2) * (k : ℝ) * Real.log k :=
    (((tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop J, hratio, hev_klog] with k hkJ hrat hC
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := le_max_right J₀ 2; omega : 1 < k))
  have hterm : ∀ j ∈ Finset.Ico J k,
      Real.log (Nat.nth Nat.Prime j : ℝ) ≤ (1 + ε / 2) * Real.log (k : ℝ) := fun j hj ↦ by
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
    have hp_le := (hJ₀ j ((le_max_left J₀ 2).trans (Finset.mem_Ico.mp hj).1)).2
    have hj1_le_k : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hlogj_le := Real.log_le_log (by positivity : (0 : ℝ) < (j : ℝ) + 1) hj1_le_k
    have hlogj_nn : 0 ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 1))
    exact (Real.log_le_log hp_pos (hp_le.trans (by nlinarith))).trans
      ((div_le_iff₀ hlogk_pos).mp hrat)
  have hsplit : Finset.range k = Finset.range J ∪ Finset.Ico J k := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range J) (Finset.Ico J k) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦
      by rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [log_kthPrimorial_eq_sum k, hsplit, Finset.sum_union hdisj]
  have hsum_ico : ∑ j ∈ Finset.Ico J k, Real.log (Nat.nth Nat.Prime j : ℝ) ≤
      ((k - J : ℕ) : ℝ) * ((1 + ε / 2) * Real.log (k : ℝ)) := by
    simpa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have hkJ_le : ((k - J : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k J
  have hnonneg : 0 ≤ (1 + ε / 2) * Real.log (k : ℝ) := by positivity
  calc C + ∑ j ∈ Finset.Ico J k, Real.log (Nat.nth Nat.Prime j : ℝ)
      ≤ C + ((k - J : ℕ) : ℝ) * ((1 + ε / 2) * Real.log (k : ℝ)) := by gcongr
    _ ≤ C + (k : ℝ) * ((1 + ε / 2) * Real.log (k : ℝ)) := by gcongr
    _ ≤ (ε / 2) * (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) * ((1 + ε / 2) * Real.log (k : ℝ)) := by
        gcongr
    _ = (1 + ε) * (k : ℝ) * Real.log (k : ℝ) := by ring

/-- Primorial asymptotic bounds: for every $\varepsilon > 0$, eventually as $k \to \infty$ the
$k$th primorial satisfies $k \ln k \le \ln(p_1 \cdots p_k) \le (1 + \varepsilon) k \ln k$. -/
theorem eventually_log_kthPrimorial_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (k : ℝ) * Real.log k ≤ Real.log (kthPrimorial k) ∧
        Real.log (kthPrimorial k) ≤ (1 + ε) * k * Real.log k :=
  eventually_lower_log_kthPrimorial.and (eventually_upper_log_kthPrimorial hε)

/-! ### Elementary Divisor-Box Lower Bound and `lem:f(n)` -/

private lemma prod_divisors_kthPrimorial (k : ℕ) (hk : 1 ≤ k) :
    ∏ d ∈ (kthPrimorial k).divisors, (d : ℝ) = (kthPrimorial k : ℝ) ^ (2 ^ (k - 1)) := by
  let n := kthPrimorial k; let D := n.divisors; have hn := kthPrimorial_pos k
  have hinv : ∏ d ∈ D, (d : ℝ) = ∏ d ∈ D, ((n / d : ℕ) : ℝ) := Finset.prod_bij (fun d _ ↦ n / d)
    (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn.ne'⟩)
    (fun a ha b hb h ↦ by
      calc a = n / (n / a) := (Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn.ne').symm
        _ = n / (n / b) := by rw [h]
        _ = b := Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn.ne')
    (fun d hd ↦ ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),
      hn.ne'⟩, Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne'⟩)
    (fun d hd ↦ congrArg Nat.cast (Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne').symm)
  have hsq : (∏ d ∈ D, (d : ℝ)) ^ 2 = ((n : ℝ) ^ (2 ^ (k - 1))) ^ 2 := by
    calc (∏ d ∈ D, (d : ℝ)) ^ 2 = (∏ d ∈ D, (d : ℝ)) * (∏ d ∈ D, (d : ℝ)) := sq _
      _ = (∏ d ∈ D, (d : ℝ)) * (∏ d ∈ D, ((n / d : ℕ) : ℝ)) := by nth_rw 2 [hinv]
      _ = ∏ d ∈ D, (d : ℝ) * ((n / d : ℕ) : ℝ) := Finset.prod_mul_distrib.symm
      _ = ∏ _d ∈ D, (n : ℝ) := Finset.prod_congr rfl fun d hd ↦ by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      _ = (n : ℝ) ^ (2 ^ k) := by rw [Finset.prod_const, card_divisors_kthPrimorial k]
      _ = ((n : ℝ) ^ (2 ^ (k - 1))) ^ 2 := by rw [← pow_mul, ← pow_succ]; congr 2; omega
  have hlhs_nn : 0 ≤ ∏ d ∈ D, (d : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hrhs_nn : 0 ≤ (n : ℝ) ^ (2 ^ (k - 1)) := by positivity
  nlinarith [sq_nonneg ((∏ d ∈ D, (d : ℝ)) - (n : ℝ) ^ (2 ^ (k - 1)))]

/-- Elementary Bowman--Erd\H{o}s--Odlyzko-type lower bound via the divisor-box injection: for
every $k \ge 2$ and $n = p_1 \cdots p_k$, $f(n) \ge n^{2^{k - 1} - 1} / 2^{k(2^k - 1)}$. -/
theorem divisorPartitionCount_kthPrimorial_ge {k : ℕ} (hk : 2 ≤ k) :
    (kthPrimorial k : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ) / (2 : ℝ) ^ (k * (2 ^ k - 1)) ≤
      (divisorPartitionCount (kthPrimorial k) : ℝ) := by
  classical
  let n := kthPrimorial k; let D := n.divisors; let D' := D.erase 1
  have hn := kthPrimorial_pos k; have h1D : 1 ∈ D := Nat.one_mem_divisors.mpr hn.ne'
  have hcardD' : D'.card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem h1D, card_divisors_kthPrimorial k]
  let box : Finset ((d : D') → ℕ) := Fintype.piFinset fun d : D' ↦ Finset.Iic (n / (2 ^ k * d.1))
  let Φ : ((d : D') → ℕ) → CycleSum := fun g ↦
    (n - ∑ d : D', d.1 * g d) • cycle 1 + ∑ d : D', g d • cycle d.1
  have hsum_le : ∀ g ∈ box, ∑ d : D', d.1 * g d ≤ n := fun g hg ↦ by
    have hg_le : ∀ d : D', d.1 * g d ≤ n / 2 ^ k := fun d ↦
      (Nat.le_div_iff_mul_le (by positivity)).mpr <| by
        calc d.1 * g d * 2 ^ k = (2 ^ k * d.1) * g d := by ring
          _ ≤ (2 ^ k * d.1) * (n / (2 ^ k * d.1)) :=
              Nat.mul_le_mul_left _ (Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hg d))
          _ ≤ n := Nat.mul_div_le n (2 ^ k * d.1)
    calc ∑ d : D', d.1 * g d ≤ ∑ _d : D', n / 2 ^ k := Finset.sum_le_sum fun d _ ↦ hg_le d
      _ = (2 ^ k - 1) * (n / 2 ^ k) := by simp [hcardD']
      _ ≤ 2 ^ k * (n / 2 ^ k) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ n := Nat.mul_div_le n _
  have hΦ_mem : ∀ g ∈ box, Φ g ∈ restrictedCycles n D := fun g hg ↦ by
    rw [mem_restrictedCycles]; refine ⟨?_, fun l hl ↦ ?_⟩
    · simp only [Φ, size.map_add, map_nsmul, smul_eq_mul, size_cycle, mul_one, map_sum]
      rw [Finset.sum_congr rfl (fun d _ ↦ mul_comm (g d) d.1)]
      exact Nat.sub_add_cancel (hsum_le g hg)
    · rw [support_add, Finset.mem_union] at hl; rcases hl with hl1 | hlsum
      · have hsub : ((n - ∑ d : D', d.1 * g d) • cycle 1).support ⊆ {1} := by
          rw [support_nsmul, support_cycle]; split_ifs <;> simp
        exact Finset.mem_singleton.mp (hsub hl1) ▸ h1D
      · obtain ⟨d, _, hld⟩ := Finset.mem_biUnion.mp
          (support_sum_subset (Finset.univ : Finset D') (fun d ↦ g d • cycle d.1) hlsum)
        have hd_sub : (g d • cycle d.1).support ⊆ {d.1} := by
          rw [support_nsmul, support_cycle]; split_ifs <;> simp
        exact Finset.mem_singleton.mp (hd_sub hld) ▸ Finset.erase_subset 1 D d.2
  have hΦ_inj : Set.InjOn Φ box := fun g₁ _ g₂ _ h ↦ by
    ext d₀; have hd₀_ne1 : d₀.1 ≠ 1 := (Finset.mem_erase.mp d₀.2).1
    have hd₀_pos : 0 < d₀.1 := Nat.pos_of_mem_divisors (Finset.erase_subset 1 D d₀.2)
    have hcoeff : ∀ g : (d : D') → ℕ, (Φ g).coeff d₀.1 = g d₀ := fun g ↦ by
      simp only [Φ, coeff_add, coeff_nsmul, coeff_sum]
      have h1 : (cycle 1).coeff d₀.1 = 0 := by rw [coeff_cycle]; simp [hd₀_ne1]
      have hsum : ∑ d : D', g d * (cycle d.1).coeff d₀.1 = g d₀ := by
        rw [Finset.sum_eq_single d₀ (fun d _ hne ↦ by
          have hv : d.1 ≠ d₀.1 := fun hv ↦ hne (Subtype.ext hv)
          rw [coeff_cycle]; simp [hv.symm]) (fun hmem ↦ False.elim (hmem (Finset.mem_univ d₀)))]
        rw [coeff_cycle_self hd₀_pos, mul_one]
      rw [h1, mul_zero, zero_add, hsum]
    rw [← hcoeff g₁, ← hcoeff g₂, h]
  have hcard_le : box.card ≤ divisorPartitionCount n := by
    rw [divisorPartitionCount_def]; exact Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
  have hprod_ge : ∏ d : D', ((n : ℝ) / ((2 : ℝ) ^ k * (d.1 : ℝ))) ≤ (box.card : ℝ) := by
    simp only [box, Fintype.card_piFinset, Nat.card_Iic, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun d _ ↦ by positivity) fun d _ ↦ ?_
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors (Finset.erase_subset 1 D d.2)
    have hlt : n < (n / (2 ^ k * d.1) + 1) * (2 ^ k * d.1) := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (mul_pos (by positivity) hd_pos)
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hlt.le)
  have hprod_D' : ∏ d : D', (d.1 : ℝ) = (n : ℝ) ^ (2 ^ (k - 1)) := by
    rw [Finset.prod_coe_sort D' (fun d ↦ (d : ℝ))]
    have hmul := Finset.mul_prod_erase D (fun d ↦ (d : ℝ)) h1D
    rw [Nat.cast_one, one_mul] at hmul; rw [hmul]; exact prod_divisors_kthPrimorial k (by omega)
  have hprod_eval : ∏ d : D', ((n : ℝ) / ((2 : ℝ) ^ k * (d.1 : ℝ))) =
      (n : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ) / (2 : ℝ) ^ (k * (2 ^ k - 1)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcardD',
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcardD',
      hprod_D', ← pow_mul, mul_comm k (2 ^ k - 1)]
    have hpow_n :
        (n : ℝ) ^ (2 ^ k - 1) = (n : ℝ) ^ (2 ^ (k - 1) - 1) * (n : ℝ) ^ (2 ^ (k - 1)) := by
      rw [← pow_add]; congr 1
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      have hge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; omega
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2_ne : (2 : ℝ) ^ (k * (2 ^ k - 1)) ≠ 0 := by positivity
    rw [hpow_n]; field_simp [hn_ne, h2_ne]
  exact (hprod_eval ▸ hprod_ge).trans (by exact_mod_cast hcard_le)

/-- Lower bound for `divisorPartitionCount` on primorial numbers: for every $\varepsilon > 0$,
eventually as $k \to \infty$, with $n = p_1 \cdots p_k$,
$f(n) \ge n^{2^{\frac{\ln n}{(1 + \varepsilon) \ln \ln n}}}$. -/
theorem eventually_kthPrimorial_divisorPartitionCount_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (kthPrimorial k : ℝ) ^
          ((2 : ℝ) ^ (Real.log (kthPrimorial k) /
            ((1 + ε) * Real.log (Real.log (kthPrimorial k))))) ≤
        (divisorPartitionCount (kthPrimorial k) : ℝ) := by
  let r : ℝ := (1 + ε / 2) / (1 + ε)
  have hr_lt : r < 1 := by dsimp only [r]; rw [div_lt_one (by linarith)]; linarith
  have hev_k_gap : ∀ᶠ k : ℕ in atTop, r * (k : ℝ) ≤ (k : ℝ) - 2 :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hr_lt)).eventually_ge_atTop
      2).mono fun _ hk ↦ by linarith
  have hlog_ge :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 * Real.log 2)
  filter_upwards [eventually_ge_atTop 4, eventually_log_kthPrimorial_bounds (half_pos hε),
    hev_k_gap, hlog_ge] with k hk4 ⟨hprim_lo, hprim_hi⟩ hgap hlogk
  let n := kthPrimorial k; have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) :=
    one_le_log_of_exp_one_le (exp_one_le_four.trans (by exact_mod_cast hk4))
  have hk_le_logn : (k : ℝ) ≤ Real.log (n : ℝ) := by nlinarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hk_pos hk_le_logn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (kthPrimorial_pos k)
  have hexp_inner : Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ))) ≤ (k : ℝ) - 2 := by
    calc Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ)))
        ≤ ((1 + ε / 2) * (k : ℝ) * Real.log (k : ℝ)) / ((1 + ε) * Real.log (k : ℝ)) :=
          div_le_div₀ (by positivity) hprim_hi (by positivity)
            (mul_le_mul_of_nonneg_left (Real.log_le_log hk_pos hk_le_logn) (by linarith))
      _ = r * (k : ℝ) := by dsimp only [r]; field_simp [show Real.log (k : ℝ) ≠ 0 by linarith]
      _ ≤ (k : ℝ) - 2 := hgap
  have hpow2_le : (2 : ℝ) ^ (Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ)))) ≤
      (2 : ℝ) ^ (k - 2 : ℕ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_inner
    rwa [← Real.rpow_natCast, Nat.cast_sub hk2, Nat.cast_two]
  have h2km1 : (2 : ℕ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
  have h2k : (2 : ℕ) ^ k = 4 * 2 ^ (k - 2) := by
    rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num
  have hmul2 : ((k * (2 ^ k - 1) : ℕ) : ℝ) * Real.log 2 / Real.log (n : ℝ) ≤
      ((2 ^ (k - 2) : ℕ) : ℝ) / 2 := by
    have hkmul : ((k * (2 ^ k - 1) : ℕ) : ℝ) ≤ (k : ℝ) * (2 ^ k : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left k (Nat.sub_le (2 ^ k) 1)
    calc ((k * (2 ^ k - 1) : ℕ) : ℝ) * Real.log 2 / Real.log (n : ℝ)
        ≤ (k : ℝ) * (2 ^ k : ℝ) * Real.log 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hkmul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
          hlogn_pos.le
      _ ≤ (k : ℝ) * (2 ^ k : ℝ) * Real.log 2 / ((k : ℝ) * Real.log (k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity)
            (mul_pos hk_pos (by linarith : 0 < Real.log (k : ℝ))) hprim_lo
      _ = (2 ^ k : ℝ) * Real.log 2 / Real.log (k : ℝ) := by field_simp [hk_pos.ne']
      _ ≤ (2 ^ k : ℝ) * Real.log 2 / (8 * Real.log 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogk
      _ = ((2 ^ (k - 2) : ℕ) : ℝ) / 2 := by
          have hk4' : (2 ^ k : ℝ) = 4 * ((2 ^ (k - 2) : ℕ) : ℝ) := by exact_mod_cast h2k
          rw [hk4']; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring
  have hk1_cast : ((2 ^ (k - 1) - 1 : ℕ) : ℝ) = 2 * ((2 ^ (k - 2) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, h2km1]; push_cast; ring
  have h4_nat : (4 : ℕ) ≤ 2 ^ (k - 2) :=
    (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k - 2)
  have hge4r : (4 : ℝ) ≤ (2 : ℝ) ^ (k - 2 : ℕ) := by exact_mod_cast h4_nat
  have hdiff_ge : (2 : ℝ) ^ (k - 2 : ℕ) ≤ ((2 ^ (k - 1) - 1 : ℕ) : ℝ) -
      ((k * (2 ^ k - 1) : ℕ) : ℝ) * Real.log 2 / Real.log (n : ℝ) := by
    push_cast at hk1_cast hmul2 ⊢; linarith
  have hexp_outer : (2 : ℝ) ^ (Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ)))) *
      Real.log (n : ℝ) ≤ ((2 ^ (k - 1) - 1 : ℕ) : ℝ) * Real.log (n : ℝ) -
        ((k * (2 ^ k - 1) : ℕ) : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right (hpow2_le.trans hdiff_ge) hlogn_pos.le
    rwa [sub_mul, div_mul_cancel₀ _ hlogn_pos.ne'] at h
  have hrpow_le : (n : ℝ) ^ ((2 : ℝ) ^ (Real.log (n : ℝ) /
      ((1 + ε) * Real.log (Real.log (n : ℝ))))) ≤
        (n : ℝ) ^ (2 ^ (k - 1) - 1 : ℕ) / (2 : ℝ) ^ (k * (2 ^ k - 1)) := by
    have hden : (2 : ℝ) ^ (k * (2 ^ k - 1)) =
        Real.exp (Real.log 2 * ((k * (2 ^ k - 1) : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.rpow_def_of_pos hn_pos, ← Real.rpow_natCast (n : ℝ), Real.rpow_def_of_pos hn_pos,
      hden, ← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith)
  exact hrpow_le.trans (divisorPartitionCount_kthPrimorial_ge hk2)

/-- Super-polynomiality of `divisorPartitionCount`: for every $d \in \mathbb{N}$, there exist
infinitely many $n \in \mathbb{N}$ with $n^d < f(n)$. -/
theorem frequently_pow_lt_divisorPartitionCount (d : ℕ) :
    ∃ᶠ n : ℕ in Filter.atTop, n ^ d < divisorPartitionCount n := by
  have hlog_div : Tendsto (fun k : ℕ ↦
      Real.log (kthPrimorial k : ℝ) / (2 * Real.log (Real.log (kthPrimorial k : ℝ))))
      atTop atTop := by
    have hcomp := (tendsto_id_div_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
        strictMono_kthPrimorial.tendsto_atTop))
    exact hcomp.congr fun k ↦ by dsimp only [Function.comp_def]; ring
  have hev_k := (eventually_kthPrimorial_divisorPartitionCount_ge (ε := 1) one_pos).and
    ((hlog_div.eventually_ge_atTop ((d : ℝ) + 1)).and (eventually_ge_atTop 2))
  rw [Filter.frequently_atTop]; intro N; obtain ⟨K, hK⟩ := eventually_atTop.mp hev_k
  let k := max K N; obtain ⟨hf_k, hdiv_ge, hk2⟩ := hK k (le_max_left K N); let n := kthPrimorial k
  have hn_ge_k : k ≤ n := strictMono_kthPrimorial.id_le k
  refine ⟨n, (le_max_right K N).trans hn_ge_k, ?_⟩
  have hpow2_ge : ((d : ℝ) + 1) ≤
      (2 : ℝ) ^ (Real.log (n : ℝ) / ((1 + 1) * Real.log (Real.log (n : ℝ)))) := by
    have hreal : (d : ℝ) + 1 ≤ (2 : ℝ) ^ (d + 1 : ℕ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by push_cast; norm_num; exact hdiv_ge :
        ((d + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / ((1 + 1) * Real.log (Real.log (n : ℝ))))
    rw [Real.rpow_natCast] at hle; exact hreal.trans hle
  have h1 : ((n ^ d : ℕ) : ℝ) < (n : ℝ) ^ ((d : ℝ) + 1) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast (by have := (show 2 ≤ k from hk2).trans hn_ge_k; omega : 1 < n))
      (by linarith)
  exact Nat.cast_lt.mp ((h1.trans_le (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by have := (show 2 ≤ k from hk2).trans hn_ge_k; omega : 1 ≤ n))
    hpow2_ge)).trans_le hf_k)

/-! ### General Bowman--Erd\H{o}s--Odlyzko Bounds -/

private lemma prod_divisors_erase_one_eq_rpow {n : ℕ} (hn : 1 ≤ n) :
    ∏ a ∈ n.divisors.erase 1, (a : ℝ) = (n : ℝ) ^ ((n.divisors.card : ℝ) / 2) := by
  let D := n.divisors; have hn0 : n ≠ 0 := by omega
  have h1D : 1 ∈ D := Nat.one_mem_divisors.mpr hn0
  have hinv : ∏ a ∈ D, (a : ℝ) = ∏ a ∈ D, ((n / a : ℕ) : ℝ) := Finset.prod_bij (fun a _ ↦ n / a)
    (fun a ha ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hn0⟩)
    (fun a ha b hb h ↦ by
      calc a = n / (n / a) := (Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn0).symm
        _ = n / (n / b) := by rw [h]
        _ = b := Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn0)
    (fun a ha ↦ ⟨n / a, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha),
      hn0⟩, Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn0⟩)
    (fun a ha ↦ congrArg Nat.cast (Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn0).symm)
  have hsq : (∏ a ∈ D, (a : ℝ)) ^ 2 = ((n : ℝ) ^ ((D.card : ℝ) / 2)) ^ 2 := by
    calc (∏ a ∈ D, (a : ℝ)) ^ 2 = (∏ a ∈ D, (a : ℝ)) * (∏ a ∈ D, ((n / a : ℕ) : ℝ)) := by
          rw [sq]; nth_rw 2 [hinv]
      _ = ∏ a ∈ D, (a : ℝ) * ((n / a : ℕ) : ℝ) := Finset.prod_mul_distrib.symm
      _ = ∏ _a ∈ D, (n : ℝ) := Finset.prod_congr rfl fun a ha ↦ by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
      _ = (n : ℝ) ^ D.card := by rw [Finset.prod_const]
      _ = ((n : ℝ) ^ ((D.card : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n)]
          push_cast; rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hlhs : 0 ≤ ∏ a ∈ D, (a : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hrhs : 0 ≤ (n : ℝ) ^ ((D.card : ℝ) / 2) := by positivity
  have hprodD : ∏ a ∈ D, (a : ℝ) = (n : ℝ) ^ ((D.card : ℝ) / 2) := by
    nlinarith [sq_nonneg ((∏ a ∈ D, (a : ℝ)) - (n : ℝ) ^ ((D.card : ℝ) / 2))]
  have hmul := Finset.mul_prod_erase D (fun a ↦ (a : ℝ)) h1D
  rw [Nat.cast_one, one_mul] at hmul; exact hmul.trans hprodD

/-- Universal elementary lower bound on $f(n)$ for every $n \ge 1$: with $d = \mathrm{div}(n)$,
$f(n) \ge n^{d / 2 - 1} / d^{d - 1}$. -/
theorem divisorPartitionCount_ge_rpow_div_pow {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((n.divisors.card : ℝ) / 2 - 1) /
        (n.divisors.card : ℝ) ^ (n.divisors.card - 1) ≤
      (divisorPartitionCount n : ℝ) := by
  classical
  let D := n.divisors; let D' := D.erase 1; let d := D.card
  have hn0 : n ≠ 0 := by omega
  have h1D : 1 ∈ D := Nat.one_mem_divisors.mpr hn0
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨1, h1D⟩
  have hcardD' : D'.card = d - 1 := Finset.card_erase_of_mem h1D
  let box : Finset ((a : D') → ℕ) := Fintype.piFinset fun a : D' ↦ Finset.Iic (n / (d * a.1))
  let Φ : ((a : D') → ℕ) → CycleSum := fun g ↦
    (n - ∑ a : D', a.1 * g a) • cycle 1 + ∑ a : D', g a • cycle a.1
  have hsum_le : ∀ g ∈ box, ∑ a : D', a.1 * g a ≤ n := fun g hg ↦ by
    have hg_le : ∀ a : D', a.1 * g a ≤ n / d := fun a ↦
      (Nat.le_div_iff_mul_le hd_pos).mpr <| by
        calc a.1 * g a * d = (d * a.1) * g a := by ring
          _ ≤ (d * a.1) * (n / (d * a.1)) :=
              Nat.mul_le_mul_left _ (Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hg a))
          _ ≤ n := Nat.mul_div_le n (d * a.1)
    calc ∑ a : D', a.1 * g a ≤ ∑ _a : D', n / d := Finset.sum_le_sum fun a _ ↦ hg_le a
      _ = (d - 1) * (n / d) := by simp [hcardD']
      _ ≤ d * (n / d) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ n := Nat.mul_div_le n d
  have hΦ_mem : ∀ g ∈ box, Φ g ∈ restrictedCycles n D := fun g hg ↦ by
    rw [mem_restrictedCycles]; refine ⟨?_, fun l hl ↦ ?_⟩
    · simp only [Φ, size.map_add, map_nsmul, smul_eq_mul, size_cycle, mul_one, map_sum]
      rw [Finset.sum_congr rfl (fun a _ ↦ mul_comm (g a) a.1)]
      exact Nat.sub_add_cancel (hsum_le g hg)
    · rw [support_add, Finset.mem_union] at hl; rcases hl with hl1 | hlsum
      · have hsub : ((n - ∑ a : D', a.1 * g a) • cycle 1).support ⊆ {1} := by
          rw [support_nsmul, support_cycle]; split_ifs <;> simp
        exact Finset.mem_singleton.mp (hsub hl1) ▸ h1D
      · obtain ⟨a, _, hla⟩ := Finset.mem_biUnion.mp
          (support_sum_subset (Finset.univ : Finset D') (fun a ↦ g a • cycle a.1) hlsum)
        have ha_sub : (g a • cycle a.1).support ⊆ {a.1} := by
          rw [support_nsmul, support_cycle]; split_ifs <;> simp
        exact Finset.mem_singleton.mp (ha_sub hla) ▸ Finset.erase_subset 1 D a.2
  have hΦ_inj : Set.InjOn Φ box := fun g₁ _ g₂ _ h ↦ by
    ext a₀; have ha₀_ne1 : a₀.1 ≠ 1 := (Finset.mem_erase.mp a₀.2).1
    have ha₀_pos : 0 < a₀.1 := Nat.pos_of_mem_divisors (Finset.erase_subset 1 D a₀.2)
    have hcoeff : ∀ g : (a : D') → ℕ, (Φ g).coeff a₀.1 = g a₀ := fun g ↦ by
      simp only [Φ, coeff_add, coeff_nsmul, coeff_sum]
      have h1 : (cycle 1).coeff a₀.1 = 0 := by rw [coeff_cycle]; simp [ha₀_ne1]
      have hsum : ∑ a : D', g a * (cycle a.1).coeff a₀.1 = g a₀ := by
        rw [Finset.sum_eq_single a₀ (fun a _ hne ↦ by
          have hv : a.1 ≠ a₀.1 := fun hv ↦ hne (Subtype.ext hv)
          rw [coeff_cycle]; simp [hv.symm]) (fun hmem ↦ False.elim (hmem (Finset.mem_univ a₀)))]
        rw [coeff_cycle_self ha₀_pos, mul_one]
      rw [h1, mul_zero, zero_add, hsum]
    rw [← hcoeff g₁, ← hcoeff g₂, h]
  have hcard_le : box.card ≤ divisorPartitionCount n := by
    rw [divisorPartitionCount_def]; exact Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
  have hprod_ge : ∏ a : D', ((n : ℝ) / ((d : ℝ) * (a.1 : ℝ))) ≤ (box.card : ℝ) := by
    simp only [box, Fintype.card_piFinset, Nat.card_Iic, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun a _ ↦ by positivity) fun a _ ↦ ?_
    have ha_pos : 0 < a.1 := Nat.pos_of_mem_divisors (Finset.erase_subset 1 D a.2)
    have hlt : n < (n / (d * a.1) + 1) * (d * a.1) := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (mul_pos hd_pos ha_pos)
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hlt.le)
  have hprod_D' : ∏ a : D', (a.1 : ℝ) = (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Finset.prod_coe_sort D' (fun a ↦ (a : ℝ))]
    exact prod_divisors_erase_one_eq_rpow hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod_eval : ∏ a : D', ((n : ℝ) / ((d : ℝ) * (a.1 : ℝ))) =
      (n : ℝ) ^ ((d : ℝ) / 2 - 1) / (d : ℝ) ^ (d - 1) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcardD',
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcardD',
      hprod_D', ← Real.rpow_natCast (n : ℝ), Nat.cast_sub hd_pos, Nat.cast_one,
      mul_comm ((d : ℝ) ^ _), ← div_div, ← Real.rpow_sub hn_pos]
    congr 2; ring
  exact (hprod_eval ▸ hprod_ge).trans (by exact_mod_cast hcard_le)

/-- Universal elementary upper bound on $f(n)$ for every $n \ge 1$: with $d = \mathrm{div}(n)$,
$f(n) \le 2^{d - 1} n^{d / 2 - 1}$. -/
theorem divisorPartitionCount_le_two_pow_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    (divisorPartitionCount n : ℝ) ≤
      (2 : ℝ) ^ (n.divisors.card - 1) * (n : ℝ) ^ ((n.divisors.card : ℝ) / 2 - 1) := by
  classical
  let D := n.divisors; let D' := D.erase 1; let d := D.card
  have hn0 : n ≠ 0 := by omega
  have h1D : 1 ∈ D := Nat.one_mem_divisors.mpr hn0
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨1, h1D⟩
  have hcardD' : D'.card = d - 1 := Finset.card_erase_of_mem h1D
  let upperBox : Finset ((a : D') → ℕ) := Fintype.piFinset fun a : D' ↦ Finset.Iic (n / a.1)
  let Ψ : CycleSum → ((a : D') → ℕ) := fun X a ↦ X.coeff a.1
  have hΨ_mem : ∀ X ∈ restrictedCycles n D, Ψ X ∈ upperBox := fun X hX ↦ by
    obtain ⟨hX_sz, _⟩ := mem_restrictedCycles.mp hX
    rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Iic]
    have ha_pos : 0 < a.1 := Nat.pos_of_mem_divisors (Finset.erase_subset 1 D a.2)
    refine (Nat.le_div_iff_mul_le ha_pos).mpr ?_
    dsimp only [Ψ]; by_cases h0 : X.coeff a.1 = 0
    · simp [h0]
    · rw [mul_comm, ← hX_sz, size_def]
      exact Finset.single_le_sum (f := fun l ↦ l * X.coeff l) (fun _ _ ↦ Nat.zero_le _)
        (mem_support_iff.mpr (Nat.pos_of_ne_zero h0))
  have hsz_split : ∀ X ∈ restrictedCycles n D,
      X.coeff 1 + ∑ a ∈ D', a * X.coeff a = n := fun X hX ↦ by
    obtain ⟨hX_sz, hX_supp⟩ := mem_restrictedCycles.mp hX
    have hsumD : ∑ a ∈ D, a * X.coeff a = n := by
      rw [← hX_sz, size_def]; symm
      refine Finset.sum_subset hX_supp fun a _ ha ↦ ?_
      have hc0 : X.coeff a = 0 := by
        by_contra hne; exact ha (mem_support_iff.mpr (Nat.pos_of_ne_zero hne))
      simp [hc0]
    have h := Finset.add_sum_erase D (fun a ↦ a * X.coeff a) h1D
    rw [one_mul] at h; exact h.trans hsumD
  have hΨ_inj : Set.InjOn Ψ (restrictedCycles n D) := fun X hX Y hY hXY ↦ by
    apply ext_coeff; intro l _
    by_cases hlD : l ∈ D
    · by_cases hl1 : l = 1
      · subst hl1
        have hsum_eq : ∑ a ∈ D', a * X.coeff a = ∑ a ∈ D', a * Y.coeff a :=
          Finset.sum_congr rfl fun a ha ↦ by
            have := congrFun hXY ⟨a, ha⟩; dsimp only [Ψ] at this; rw [this]
        have hX1 := hsz_split X hX; have hY1 := hsz_split Y hY; omega
      · exact congrFun hXY ⟨l, Finset.mem_erase.mpr ⟨hl1, hlD⟩⟩
    · have hX0 : X.coeff l = 0 := by
        by_contra hne
        exact hlD ((mem_restrictedCycles.mp hX).2 (mem_support_iff.mpr (Nat.pos_of_ne_zero hne)))
      have hY0 : Y.coeff l = 0 := by
        by_contra hne
        exact hlD ((mem_restrictedCycles.mp hY).2 (mem_support_iff.mpr (Nat.pos_of_ne_zero hne)))
      rw [hX0, hY0]
  have hcard_le : divisorPartitionCount n ≤ upperBox.card := by
    rw [divisorPartitionCount_def]; exact Finset.card_le_card_of_injOn Ψ hΨ_mem hΨ_inj
  have hbox_le : (upperBox.card : ℝ) ≤ ∏ a : D', (2 * (n : ℝ) / (a.1 : ℝ)) := by
    simp only [upperBox, Fintype.card_piFinset, Nat.card_Iic, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun a _ ↦ ?_
    have ha_mem : a.1 ∈ D := Finset.erase_subset 1 D a.2
    have ha_pos : 0 < a.1 := Nat.pos_of_mem_divisors ha_mem
    have ha_le_n : a.1 ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors ha_mem)
    have hdiv_pos : 1 ≤ n / a.1 := Nat.div_pos ha_le_n ha_pos
    have h2 : (n / a.1 + 1) * a.1 ≤ 2 * n := by
      calc (n / a.1 + 1) * a.1 ≤ (2 * (n / a.1)) * a.1 := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (n / a.1 * a.1) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n a.1)
    exact (le_div_iff₀ (Nat.cast_pos.mpr ha_pos)).mpr (by exact_mod_cast h2)
  have hprod_D' : ∏ a : D', (a.1 : ℝ) = (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Finset.prod_coe_sort D' (fun a ↦ (a : ℝ))]
    exact prod_divisors_erase_one_eq_rpow hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod_eval : ∏ a : D', (2 * (n : ℝ) / (a.1 : ℝ)) =
      (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ ((d : ℝ) / 2 - 1) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hcardD', Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcardD',
      hprod_D', mul_div_assoc, ← Real.rpow_natCast (n : ℝ), Nat.cast_sub hd_pos, Nat.cast_one,
      ← Real.rpow_sub hn_pos]
    congr 2; ring
  exact (by exact_mod_cast hcard_le : (divisorPartitionCount n : ℝ) ≤ upperBox.card).trans
    (hbox_le.trans hprod_eval.le)

/-- Counterexample to the literal $(1 + \varepsilon)$ lower bound in `\label{eq:BEO}`: for every
$\varepsilon > 0$, eventually as $k \to \infty$ the $k$th primorial $n = p_1 \cdots p_k$ strictly
violates $(1 + \varepsilon)(\mathrm{div}(n)/2 - 1)\ln n \le \ln f(n)$. -/
theorem eventually_kthPrimorial_not_beo_one_add_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Real.log (divisorPartitionCount (kthPrimorial k)) <
        (1 + ε) * (((kthPrimorial k).divisors.card : ℝ) / 2 - 1) *
          Real.log (kthPrimorial k) := by
  have hlog_tend : Tendsto (fun k : ℕ ↦ Real.log (kthPrimorial k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      strictMono_kthPrimorial.tendsto_atTop)
  filter_upwards [eventually_ge_atTop 2,
    hlog_tend.eventually_gt_atTop (4 * Real.log 2 / ε)] with k hk2 hlog_gt
  let n := kthPrimorial k; let d := n.divisors.card
  have hn1 : 1 ≤ n := kthPrimorial_pos k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hd4 : 4 ≤ d := by
    rw [show d = 2 ^ k from card_divisors_kthPrimorial k]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
  have hf_pos : (0 : ℝ) < (divisorPartitionCount n : ℝ) :=
    lt_of_lt_of_le (by positivity) (divisorPartitionCount_ge_rpow_div_pow hn1)
  have hlog_ub : Real.log (divisorPartitionCount n : ℝ) ≤
      ((d : ℝ) - 1) * Real.log 2 + ((d : ℝ) / 2 - 1) * Real.log (n : ℝ) := by
    have hle := Real.log_le_log hf_pos (divisorPartitionCount_le_two_pow_mul_rpow hn1)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_rpow hn_pos, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hle
    exact hle
  have hmul_gt : 4 * Real.log 2 < ε * Real.log (n : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hlog_gt; linarith
  have hd_sub : (d : ℝ) - 1 ≤ 4 * ((d : ℝ) / 2 - 1) := by linarith
  have hstep1 : ((d : ℝ) - 1) * Real.log 2 ≤ ((d : ℝ) / 2 - 1) * (4 * Real.log 2) := by
    have := mul_le_mul_of_nonneg_right hd_sub (Real.log_pos one_lt_two).le; linarith
  have hstep2 : ((d : ℝ) / 2 - 1) * (4 * Real.log 2) <
      ((d : ℝ) / 2 - 1) * (ε * Real.log (n : ℝ)) :=
    mul_lt_mul_of_pos_left hmul_gt (by linarith)
  linarith

/-- Refutation of the literal $(1 + \varepsilon)$ lower bound in `\label{eq:BEO}`: for every
$\varepsilon > 0$, it is not the case that $(1 + \varepsilon)(\mathrm{div}(n)/2 - 1)\ln n \le
\ln f(n)$ holds for all sufficiently large $n \in \mathbb{N}$. -/
theorem not_eventually_beo_one_add_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * ((n.divisors.card : ℝ) / 2 - 1) * Real.log n ≤
        Real.log (divisorPartitionCount n) := by
  intro hev
  obtain ⟨k, hk1, hk2⟩ := ((strictMono_kthPrimorial.tendsto_atTop.eventually hev).and
    (eventually_kthPrimorial_not_beo_one_add_lower_bound hε)).exists
  linarith

private lemma eventually_log_card_divisors_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (n.divisors.card : ℝ) ≤ 2 * δ * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := 1 + 1 / (δ * Real.log 2)
  have hK_gt1 : 1 < K := by dsimp only [K]; linarith [div_pos one_pos (mul_pos hδ hlog2)]
  have hK_pos : 0 < K := by linarith
  have hlogK_nn : 0 ≤ Real.log K := (Real.log_pos hK_gt1).le
  let M : ℕ := ⌈Real.exp (Real.log 2 / δ)⌉₊
  have hbound : ∀ n : ℕ, 1 ≤ n →
      Real.log (n.divisors.card : ℝ) ≤ (M : ℝ) * Real.log K + δ * Real.log (n : ℝ) := by
    intro n hn; have hn0 : n ≠ 0 := by omega
    have hd_eq : (n.divisors.card : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.card_divisors hn0
    have hlog_d : Real.log (n.divisors.card : ℝ) =
        ∑ p ∈ n.primeFactors, Real.log ((n.factorization p + 1 : ℕ) : ℝ) := by
      rw [hd_eq, Real.log_prod]; intro p _; positivity
    have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact_mod_cast h.symm
    have hlog_n : Real.log (n : ℝ) =
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      rw [hn_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) (n.factorization p)
      · intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    have hterm : ∀ p ∈ n.primeFactors, Real.log ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < M then Real.log K else 0) +
          δ * ((n.factorization p : ℝ) * Real.log (p : ℝ)) := by
      intro p hp_mem; have hp := Nat.prime_of_mem_primeFactors hp_mem
      let e := n.factorization p
      by_cases hpM : p < M
      · simp only [hpM, ↓reduceIte]
        have hlog_p : Real.log 2 ≤ Real.log (p : ℝ) :=
          Real.log_le_log two_pos (by exact_mod_cast hp.two_le)
        have hexp_le : 1 + δ * (e : ℝ) * Real.log 2 ≤
            Real.exp (δ * ((e : ℝ) * Real.log (p : ℝ))) := by
          have hm := mul_le_mul_of_nonneg_left hlog_p (mul_nonneg hδ.le (Nat.cast_nonneg e))
          linarith [Real.add_one_le_exp (δ * ((e : ℝ) * Real.log (p : ℝ)))]
        have hK_mul : ((e + 1 : ℕ) : ℝ) ≤ K * (1 + δ * (e : ℝ) * Real.log 2) := by
          have h1 : K * (1 + δ * (e : ℝ) * Real.log 2) =
              (e : ℝ) + 1 + δ * (e : ℝ) * Real.log 2 + 1 / (δ * Real.log 2) := by
            dsimp only [K]; field_simp [(mul_pos hδ hlog2).ne']; ring
          have h2 : 0 ≤ δ * (e : ℝ) * Real.log 2 := by positivity
          have h3 : 0 ≤ 1 / (δ * Real.log 2) := by positivity
          push_cast; linarith
        have htot := hK_mul.trans (mul_le_mul_of_nonneg_left hexp_le hK_pos.le)
        have hlog_step := Real.log_le_log (by positivity) htot
        rwa [Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_step
      · simp only [hpM, ↓reduceIte, zero_add]
        have hexp_p : Real.exp (Real.log 2 / δ) ≤ (p : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp hpM)
        have hlog2_le : Real.log 2 ≤ δ * Real.log (p : ℝ) := by
          have h := Real.log_le_log (Real.exp_pos _) hexp_p
          rw [Real.log_exp] at h; linarith [(div_le_iff₀ hδ).mp h]
        have he_pow : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
          exact_mod_cast (Nat.lt_two_pow_self (n := e))
        have hlog_step := Real.log_le_log (by positivity) he_pow
        rw [Real.log_pow] at hlog_step
        calc Real.log ((e + 1 : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 := hlog_step
          _ ≤ (e : ℝ) * (δ * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg e)
          _ = δ * ((e : ℝ) * Real.log (p : ℝ)) := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [← hlog_d, Finset.sum_add_distrib, ← Finset.mul_sum, ← hlog_n,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_le : ((n.primeFactors.filter (· < M)).card : ℝ) ≤ (M : ℝ) := by
      have hsub : n.primeFactors.filter (· < M) ⊆ Finset.range M := fun p hp ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
    linarith [mul_le_mul_of_nonneg_right hcard_le hlogK_nn]
  have hev_M : ∀ᶠ n : ℕ in atTop, (M : ℝ) * Real.log K ≤ δ * Real.log (n : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hδ).eventually_ge_atTop ((M : ℝ) * Real.log K)
  filter_upwards [eventually_ge_atTop 1, hev_M] with n hn1 hM
  linarith [hbound n hn1]

/-- Repaired Bowman--Erd\H{o}s--Odlyzko estimate: for every $\varepsilon > 0$,
eventually as $n \to \infty$,
$(1 - \varepsilon)(\mathrm{div}(n)/2 - 1)\ln n \le \ln f(n) \le
(1 + \varepsilon)\frac{\mathrm{div}(n)}{2}\ln n$. -/
theorem eventually_log_divisorPartitionCount_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * ((n.divisors.card : ℝ) / 2 - 1) * Real.log n ≤
          Real.log (divisorPartitionCount n) ∧
        Real.log (divisorPartitionCount n) ≤
          (1 + ε) * ((n.divisors.card : ℝ) / 2) * Real.log n := by
  have hlog_tend := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    eventually_log_card_divisors_le (by positivity : 0 < ε / 8),
    hlog_tend.eventually_ge_atTop (2 * Real.log 2 / ε)] with n hn2 hlog_d hlog_ub_cond
  dsimp only [Function.comp_def] at hlog_ub_cond
  let d := n.divisors.card; have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hd2 : 2 ≤ d := by
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Nat.one_mem_divisors.mpr (by omega)
      · rw [Finset.mem_singleton.mp hx']; exact Nat.mem_divisors_self n (by omega)
    simpa [Finset.card_pair (by omega : 1 ≠ n)] using Finset.card_le_card hsub
  have hf_pos_real : (0 : ℝ) < (divisorPartitionCount n : ℝ) :=
    lt_of_lt_of_le (by positivity) (divisorPartitionCount_ge_rpow_div_pow hn1)
  have hf_ge1 : (1 : ℝ) ≤ (divisorPartitionCount n : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hf_pos_real)
  constructor
  · by_cases hd_eq2 : d = 2
    · have : (d : ℝ) / 2 - 1 = 0 := by rw [hd_eq2]; norm_num
      rw [this, mul_zero, zero_mul]; exact Real.log_nonneg hf_ge1
    · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
      have hlog_lb : ((d : ℝ) / 2 - 1) * Real.log (n : ℝ) - ((d : ℝ) - 1) * Real.log (d : ℝ) ≤
          Real.log (divisorPartitionCount n : ℝ) := by
        have hle := Real.log_le_log (by positivity) (divisorPartitionCount_ge_rpow_div_pow hn1)
        rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hn_pos, Real.log_pow,
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hle
        exact hle
      have hd_sub : (d : ℝ) - 1 ≤ 4 * ((d : ℝ) / 2 - 1) := by linarith
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
      have hstep1 : ((d : ℝ) - 1) * Real.log (d : ℝ) ≤
          (4 * ((d : ℝ) / 2 - 1)) * (2 * (ε / 8) * Real.log (n : ℝ)) :=
        mul_le_mul hd_sub hlog_d hlogd_nn (by linarith)
      linarith
  · have hlog_ub : Real.log (divisorPartitionCount n : ℝ) ≤
        ((d : ℝ) - 1) * Real.log 2 + ((d : ℝ) / 2 - 1) * Real.log (n : ℝ) := by
      have hle := Real.log_le_log hf_pos_real (divisorPartitionCount_le_two_pow_mul_rpow hn1)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow hn_pos, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hle
      exact hle
    have hmul : 2 * Real.log 2 ≤ ε * Real.log (n : ℝ) := by
      linarith [(div_le_iff₀ hε).mp hlog_ub_cond]
    have hd_mul : ((d : ℝ) / 2) * (2 * Real.log 2) ≤ ((d : ℝ) / 2) * (ε * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    linarith

/-! ### Irreducible Solutions, Factorizations, and Section 1 Bounds -/

/-- Number of irreducible solutions $X \in \mathrm{sol}(A, B)$. -/
noncomputable def irredSolCount (A B : CycleSum) : ℕ :=
  (@Finset.filter CycleSum Irreducible (Classical.decPred Irreducible) (solutions A B)).card

/-- Explicit definition of `irredSolCount`. -/
theorem irredSolCount_def (A B : CycleSum) :
    irredSolCount A B =
      (@Finset.filter CycleSum Irreducible (Classical.decPred Irreducible) (solutions A B)).card :=
  rfl

/-- Every irreducible solution is a solution, so `irredSolCount A B ≤ solCount A B`. -/
theorem irredSolCount_le_solCount (A B : CycleSum) : irredSolCount A B ≤ solCount A B := by
  rw [irredSolCount_def, solCount_def]
  exact Finset.card_le_card (@Finset.filter_subset _ Irreducible (Classical.decPred Irreducible) _)

private lemma irreducible_cycle_nth_prime_add_of_restricted {k : ℕ} (hk : 2 ≤ k) {Y : CycleSum}
    (hY : Y.support ⊆ (kthPrimorial (k - 1)).divisors) :
    Irreducible (cycle (Nat.nth Nat.Prime (k - 1)) + Y) := by
  let p := Nat.nth Nat.Prime (k - 1); let m := kthPrimorial (k - 1); let X := cycle p + Y
  have hp : Nat.Prime p := Nat.prime_nth_prime (k - 1)
  have hcop : Nat.Coprime m p := coprime_kthPrimorial_nth_prime (k - 1)
  have hp3 : 3 ≤ p := by
    calc 3 = Nat.nth Nat.Prime 1 := Nat.nth_prime_one_eq_three.symm
      _ ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have hXsz2 : 2 ≤ X.size := by rw [size.map_add, size_cycle]; omega
  rw [irreducible_iff_of_size_ge_two hXsz2]; rintro ⟨A, B, hAB, hA2, hB2⟩
  have hY_no_dvd : ∀ l : ℕ, p ∣ l → Y.coeff l = 0 := fun l hpl ↦ by
    by_contra hc
    have hpm := hpl.trans
      (Nat.dvd_of_mem_divisors (hY (mem_support_iff.mpr (Nat.pos_of_ne_zero hc))))
    have hg := Nat.dvd_gcd hpm (dvd_refl p); rw [hcop.gcd_eq_one] at hg; exact hp.not_dvd_one hg
  have hp0 : p ≠ 0 := hp.ne_zero
  have hX_dvd_coeff : ∀ l : ℕ, p ∣ l → X.coeff l = if l = p then 1 else 0 := fun l hpl ↦ by
    rw [coeff_add, hY_no_dvd l hpl, add_zero, coeff_cycle]; simp [hp0]
  have hXp : X.coeff p = 1 := by simpa using hX_dvd_coeff p (dvd_refl p)
  have hp_mem_or : p ∈ A.support ∨ p ∈ B.support := by
    have hABp : (A * B).coeff p = 1 := hAB ▸ hXp
    rw [coeff_mul_gcd] at hABp; by_contra hnone; rw [not_or] at hnone
    have hsum0 : (∑ a ∈ A.support, ∑ b ∈ B.support,
        if Nat.lcm a b = p then Nat.gcd a b * A.coeff a * B.coeff b else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      rw [ite_eq_right_iff]; intro hlcm; have ha_dvd : a ∣ p := hlcm ▸ Nat.dvd_lcm_left a b
      have hb_dvd : b ∣ p := hlcm ▸ Nat.dvd_lcm_right a b
      rcases hp.eq_one_or_self_of_dvd a ha_dvd with rfl | rfl
      · rcases hp.eq_one_or_self_of_dvd b hb_dvd with rfl | rfl
        · exact False.elim (hp.ne_one (by simpa using hlcm.symm))
        · exact False.elim (hnone.2 hb)
      · exact False.elim (hnone.1 ha)
    omega
  have hcontra : ∀ U V : CycleSum, X = U * V → 2 ≤ U.size → p ∈ V.support → False := by
    intro U V hUV hU2 hpV; have hU0 : U ≠ 0 := fun h ↦ by simp [h] at hU2
    have hVp : 1 ≤ V.coeff p := mem_support_iff.mp hpV; by_cases hUsub : U.support ⊆ {1}
    · have hU_supp : U.support = {1} := by
        obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hU0)
        exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_singleton.mp (hUsub hu₀) ▸ hu₀, fun u hu ↦ Finset.mem_singleton.mp (hUsub hu)⟩
      have hU1 : 2 ≤ U.coeff 1 := by
        have : U.size = U.coeff 1 := by rw [size_def, hU_supp, Finset.sum_singleton, one_mul]
        omega
      have hge2 := le_coeff_mul_of_lcm (by rw [hU_supp]; simp : 1 ∈ U.support) hpV
        (Nat.lcm_one_left p)
      rw [Nat.gcd_one_left] at hge2; nlinarith [show (U * V).coeff p = 1 from hUV ▸ hXp]
    · obtain ⟨a, haU, ha1⟩ := Finset.not_subset.mp hUsub
      have ha_ne1 : a ≠ 1 := by simpa using ha1
      have hlcm_mem : Nat.lcm a p ∈ X.support := by
        rw [hUV, support_mul, mem_lcmFinset]; exact ⟨a, haU, p, hpV, rfl⟩
      have hlcm_eq_p : Nat.lcm a p = p := by
        have hpos := mem_support_iff.mp hlcm_mem
        rw [hX_dvd_coeff (Nat.lcm a p) (Nat.dvd_lcm_right a p)] at hpos
        split_ifs at hpos with heq <;> [exact heq; exact False.elim (Nat.lt_irrefl 0 hpos)]
      have ha_dvd : a ∣ p := hlcm_eq_p ▸ Nat.dvd_lcm_left a p
      have hpU : p ∈ U.support := (hp.eq_one_or_self_of_dvd a ha_dvd).resolve_left ha_ne1 ▸ haU
      have hUp : 1 ≤ U.coeff p := mem_support_iff.mp hpU
      have h3le : 3 ≤ p * U.coeff p * V.coeff p :=
        hp3.trans ((Nat.le_mul_of_pos_right p hUp).trans (Nat.le_mul_of_pos_right _ hVp))
      have hge3 := le_coeff_mul_of_lcm hpU hpV (Nat.lcm_self p); rw [Nat.gcd_self] at hge3
      have hUVp : (U * V).coeff p = 1 := hUV ▸ hXp
      omega
  rcases hp_mem_or with hpA | hpB
  · exact hcontra B A (hAB.trans (mul_comm A B)) hB2 hpA
  · exact hcontra A B hAB hA2 hpB

private lemma divisorPartitionCount_pred_le_irredSolCount {k : ℕ} (hk : 2 ≤ k) :
    divisorPartitionCount (kthPrimorial (k - 1)) ≤
      irredSolCount (cycle (kthPrimorial k)) (kthPrimorial k • cycle (kthPrimorial k)) := by
  classical
  let m := kthPrimorial (k - 1); let p := Nat.nth Nat.Prime (k - 1); let n := kthPrimorial k
  have hn_eq : n = m * p := by
    dsimp only [n, m, p]; rw [← kthPrimorial_succ (k - 1), Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hm_pos := kthPrimorial_pos (k - 1); have hm2 : 2 ≤ m := by
    have : 1 < m := kthPrimorial_zero ▸ strictMono_kthPrimorial (by omega : 0 < k - 1); omega
  have hp3 : 3 ≤ p := by
    calc 3 = Nat.nth Nat.Prime 1 := Nat.nth_prime_one_eq_three.symm
      _ ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have hmul : m + p ≤ m * p := by nlinarith
  have hp_le_n : p ≤ n := by have := Nat.le_mul_of_pos_left p hm_pos; omega
  have hp0 : p ≠ 0 := (Nat.prime_nth_prime (k - 1)).ne_zero
  have h1m : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm_pos.ne'
  have hm_sub_n : m.divisors ⊆ n.divisors := fun d hd ↦
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans ⟨p, hn_eq⟩, (kthPrimorial_pos k).ne'⟩
  have hp_mem_n : p ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨⟨m, by rw [hn_eq, mul_comm]⟩, (kthPrimorial_pos k).ne'⟩
  let Ψ : CycleSum → CycleSum := fun Z ↦ cycle p + (Z + (n - p - m) • cycle 1)
  have hΨ_mem : ∀ Z ∈ restrictedCycles m m.divisors,
      Ψ Z ∈ @Finset.filter CycleSum Irreducible (Classical.decPred Irreducible)
        (solutions (cycle n) (n • cycle n)) := fun Z hZ ↦ by
    obtain ⟨hZ_sz, hZ_supp⟩ := mem_restrictedCycles.mp hZ
    let Y := Z + (n - p - m) • cycle 1; have hY_sz : Y.size = n - p := by
      dsimp only [Y]; rw [size.map_add, map_nsmul, smul_eq_mul, size_cycle, mul_one, hZ_sz]; omega
    have hY_supp : Y.support ⊆ m.divisors := by
      dsimp only [Y]; rw [support_add]; refine Finset.union_subset hZ_supp ?_
      rw [support_nsmul, support_cycle]; split_ifs <;> simp [h1m]
    rw [@Finset.mem_filter _ Irreducible (Classical.decPred Irreducible),
      mem_solutions_cycle_nsmul_iff (kthPrimorial_pos k)]
    refine ⟨⟨?_, ?_⟩, irreducible_cycle_nth_prime_add_of_restricted hk hY_supp⟩
    · dsimp only [Ψ]; rw [size.map_add, size_cycle, hY_sz]; omega
    · dsimp only [Ψ]; rw [support_add, support_cycle]; simp only [hp0, ↓reduceIte]
      exact Finset.union_subset (Finset.singleton_subset_iff.mpr hp_mem_n) (hY_supp.trans hm_sub_n)
  rw [divisorPartitionCount_def, irredSolCount_def]
  exact Finset.card_le_card_of_injOn Ψ hΨ_mem (fun _ _ _ _ h ↦ add_right_cancel (add_left_cancel h))

/-- Many irreducible solutions: for every $\varepsilon > 0$, eventually as $k \to \infty$, with
$n = p_1 \cdots p_k$, the number of irreducible solutions to $C_n X = n C_n$ is at least
$n^{2^{\frac{\ln n}{(1 + \varepsilon) \ln \ln n}}}$. -/
theorem eventually_kthPrimorial_irredSolCount_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (kthPrimorial k : ℝ) ^
          ((2 : ℝ) ^ (Real.log (kthPrimorial k) /
            ((1 + ε) * Real.log (Real.log (kthPrimorial k))))) ≤
        (irredSolCount (cycle (kthPrimorial k)) (kthPrimorial k • cycle (kthPrimorial k)) : ℝ) := by
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  let c : ℝ := (1 / (1 + δ) - 1 / (1 + ε)) / 2; have hc : 0 < c := by
    have : 1 / (1 + ε) < 1 / (1 + δ) :=
      one_div_lt_one_div_of_lt (by positivity) (by dsimp only [δ]; linarith)
    dsimp only [c]; linarith
  have hev_m := (tendsto_sub_atTop_nat 1).eventually
    (eventually_kthPrimorial_divisorPartitionCount_ge hδ)
  have hlog_tend : Tendsto (fun k : ℕ ↦ Real.log (kthPrimorial k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      strictMono_kthPrimorial.tendsto_atTop)
  have hev_log_n := hlog_tend.eventually_ge_atTop (Real.exp 1)
  have hev_log_m := (tendsto_sub_atTop_nat 1).eventually hev_log_n
  have hev_log_ratio : ∀ᶠ k : ℕ in atTop,
      (Real.log (Real.log (kthPrimorial k : ℝ)) + 1) / Real.log (kthPrimorial k : ℝ) ≤
        min (1 / 2) (c * (1 + δ)) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log u + 1) / u) atTop (𝓝 0) :=
      (zero_add (0 : ℝ) ▸ (tendsto_log_div_id_atTop.add tendsto_inv_atTop_zero)).congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u _; rw [add_div, inv_eq_one_div])
    exact (h1.comp hlog_tend).eventually (Iic_mem_nhds (lt_min (by norm_num) (by positivity)))
  have hev_gap : ∀ᶠ k : ℕ in atTop,
      1 ≤ c * Real.log (kthPrimorial k : ℝ) / Real.log (Real.log (kthPrimorial k : ℝ)) :=
    (((tendsto_id_div_log_atTop.const_mul_atTop hc).comp hlog_tend).eventually_ge_atTop 1).mono
      fun k hk ↦ by dsimp only [Function.comp_def] at hk; rwa [← mul_div_assoc] at hk
  filter_upwards [eventually_ge_atTop 2, hev_m, eventually_log_kthPrimorial_bounds one_pos,
    eventually_nth_prime_pred_le, hev_log_n, hev_log_m, hev_log_ratio, hev_gap] with
    k hk2 hm_bound ⟨hprim_lo, _⟩ hp_le hlog_n hlog_m hrat hgap
  let m := kthPrimorial (k - 1); let p := Nat.nth Nat.Prime (k - 1); let n := kthPrimorial k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (kthPrimorial_pos (k - 1))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_nth_prime (k - 1)).pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (kthPrimorial_pos k)
  have hn_eq : (n : ℝ) = m * p := by
    exact_mod_cast (show n = m * p by
      dsimp only [n, m, p]; rw [← kthPrimorial_succ (k - 1), Nat.sub_add_cancel (by omega : 1 ≤ k)])
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlog_n
  have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlog_m
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := by
    linarith [one_le_log_of_exp_one_le hlog_n]
  have hloglogm_pos : 0 < Real.log (Real.log (m : ℝ)) := by
    linarith [one_le_log_of_exp_one_le hlog_m]
  have hloglogm_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast strictMono_kthPrimorial.monotone (Nat.sub_le k 1)
    exact Real.log_le_log hlogm_pos (Real.log_le_log hm_pos hm_le_n)
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (Real.log (n : ℝ)) + 1 := by
    calc Real.log (p : ℝ) ≤ Real.log (2 * Real.log (n : ℝ)) :=
          Real.log_le_log hp_pos (hp_le.trans (by linarith))
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) := Real.log_mul two_ne_zero hlogn_pos.ne'
      _ ≤ Real.log (Real.log (n : ℝ)) + 1 := by linarith [log_two_le_one]
  have hlogm_eq : Real.log (m : ℝ) = Real.log (n : ℝ) - Real.log (p : ℝ) := by
    rw [hn_eq, Real.log_mul hm_pos.ne' hp_pos.ne']; ring
  have hlogp_half : Real.log (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    linarith [(div_le_iff₀ hlogn_pos).mp (hrat.trans (min_le_left _ _))]
  have hlogp_c : Real.log (p : ℝ) ≤ c * (1 + δ) * Real.log (n : ℝ) := by
    linarith [(div_le_iff₀ hlogn_pos).mp (hrat.trans (min_le_right _ _))]
  have hlogm_half : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by linarith
  have hexp_diff : Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ))) + 1 ≤
      Real.log (m : ℝ) / ((1 + δ) * Real.log (Real.log (m : ℝ))) := by
    have hstep1 := div_le_div_of_nonneg_left hlogm_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hloglogm_le (by linarith : 0 ≤ 1 + δ))
    have hc_eq : (1 / (1 + ε) + c) * (1 + δ) = 1 - c * (1 + δ) := by
      dsimp only [c]
      field_simp [show (1 + δ : ℝ) ≠ 0 by linarith, show (1 + ε : ℝ) ≠ 0 by linarith]; ring
    have hmul : (1 / (1 + ε) + c) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) / (1 + δ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
      have : (1 / (1 + ε) + c) * Real.log (n : ℝ) * (1 + δ) =
          (1 - c * (1 + δ)) * Real.log (n : ℝ) := by rw [← hc_eq]; ring
      linarith
    have hstep2 : Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ))) +
        c * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
          Real.log (m : ℝ) / ((1 + δ) * Real.log (Real.log (n : ℝ))) := by
      calc Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ))) +
              c * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
          = (1 / (1 + ε) + c) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
            field_simp [hloglogn_pos.ne', show (1 + ε : ℝ) ≠ 0 by linarith]
        _ ≤ (Real.log (m : ℝ) / (1 + δ)) / Real.log (Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hmul hloglogn_pos.le
        _ = Real.log (m : ℝ) / ((1 + δ) * Real.log (Real.log (n : ℝ))) := by
            field_simp [hloglogn_pos.ne', show (1 + δ : ℝ) ≠ 0 by linarith]
    linarith
  let E2 := (2 : ℝ) ^ (Real.log (n : ℝ) / ((1 + ε) * Real.log (Real.log (n : ℝ))))
  let E1 := (2 : ℝ) ^ (Real.log (m : ℝ) / ((1 + δ) * Real.log (Real.log (m : ℝ))))
  have hE_le : 2 * E2 ≤ E1 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_diff
    rwa [Real.rpow_add two_pos, Real.rpow_one, mul_comm E2 2] at hpow
  have hprod_le : Real.log (n : ℝ) * E2 ≤ Real.log (m : ℝ) * E1 := by
    calc Real.log (n : ℝ) * E2 = (2 * E2) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ E1 * Real.log (m : ℝ) := mul_le_mul hE_le hlogm_half (by positivity) (by positivity)
      _ = Real.log (m : ℝ) * E1 := mul_comm _ _
  have hrpow_le : (n : ℝ) ^ E2 ≤ (m : ℝ) ^ E1 := by
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hm_pos]
    exact Real.exp_le_exp.mpr hprod_le
  exact hrpow_le.trans
    (hm_bound.trans (by exact_mod_cast divisorPartitionCount_pred_le_irredSolCount hk2))

private lemma prod_map_cycle_nth_prime (k : ℕ) :
    ((Finset.range k).val.map (fun i ↦ cycle (Nat.nth Nat.Prime i))).prod =
      cycle (kthPrimorial k) := by
  induction k with
  | zero => simp [kthPrimorial_zero]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.insert_val_of_notMem Finset.notMem_range_self,
      Multiset.map_cons, Multiset.prod_cons, ih, kthPrimorial_succ]
    have hcop := coprime_kthPrimorial_nth_prime k
    rw [cycle_mul_cycle (Nat.prime_nth_prime k).pos (kthPrimorial_pos k),
      hcop.symm.gcd_eq_one, one_smul, hcop.symm.lcm_eq_mul, mul_comm]

private lemma irredSolCount_le_factCount_kthPrimorial (k : ℕ) :
    irredSolCount (cycle (kthPrimorial k)) (kthPrimorial k • cycle (kthPrimorial k)) ≤
      factCount (kthPrimorial k • cycle (kthPrimorial k)) := by
  classical
  let n := kthPrimorial k
  let M₀ : Multiset CycleSum := (Finset.range k).val.map (fun i ↦ cycle (Nat.nth Nat.Prime i))
  have hB_ne0 : n • cycle n ≠ 0 := fun h ↦ by
    have hsz := congrArg size h
    rw [map_nsmul, smul_eq_mul, size_cycle, size.map_zero] at hsz; nlinarith [kthPrimorial_pos k]
  have hM₀_irr : ∀ A ∈ M₀, Irreducible A := fun A hA ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hA
    exact irreducible_cycle_iff.mpr (Nat.prime_nth_prime i).isPrimePow
  let F : CycleSum → Multiset CycleSum := fun X ↦ M₀ + {X}
  have hF_mem : ∀ X ∈ @Finset.filter CycleSum Irreducible (Classical.decPred Irreducible)
      (solutions (cycle n) (n • cycle n)), F X ∈ irreducibleFactorizations (n • cycle n) := by
    intro X hX; rw [@Finset.mem_filter _ Irreducible (Classical.decPred Irreducible),
      mem_solutions_iff (cycle_ne_zero (kthPrimorial_pos k))] at hX
    rw [mem_irreducibleFactorizations hB_ne0]; refine ⟨fun P hP ↦ ?_, ?_⟩
    · rcases Multiset.mem_add.mp hP with h1 | h2
      · exact hM₀_irr P h1
      · exact Multiset.mem_singleton.mp h2 ▸ hX.2
    · rw [Multiset.prod_add, Multiset.prod_singleton, prod_map_cycle_nth_prime k, hX.1]
  have hF_inj : Set.InjOn F (@Finset.filter CycleSum Irreducible (Classical.decPred Irreducible)
      (solutions (cycle n) (n • cycle n))) := fun _ _ _ _ h ↦ by simpa [F] using add_left_cancel h
  rw [irredSolCount_def]; exact Finset.card_le_card_of_injOn F hF_mem hF_inj

/-- Many irreducible factorizations: for every $\varepsilon > 0$, eventually as $k \to \infty$,
with $n = p_1 \cdots p_k$, the number of irreducible factorizations of $n C_n$ is at least
$n^{2^{\frac{\ln n}{(1 + \varepsilon) \ln \ln n}}}$. -/
theorem eventually_kthPrimorial_factCount_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (kthPrimorial k : ℝ) ^
          ((2 : ℝ) ^ (Real.log (kthPrimorial k) /
            ((1 + ε) * Real.log (Real.log (kthPrimorial k))))) ≤
        (factCount (kthPrimorial k • cycle (kthPrimorial k)) : ℝ) := by
  filter_upwards [eventually_kthPrimorial_irredSolCount_ge hε] with k hk
  exact hk.trans (by exact_mod_cast irredSolCount_le_factCount_kthPrimorial k)

/-- Super-polynomial irreducible factorizations: for every $\varepsilon > 0$, for infinitely many
$n \in \mathbb{N}$ there exists a sum of cycles $B$ with $|B| = n^2$ and
$\#\mathrm{fact}(B) \ge n^{2^{\frac{\ln n}{(1 + \varepsilon) \ln \ln n}}}$. -/
theorem frequently_exists_size_sq_factCount_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in Filter.atTop, ∃ B : CycleSum, B.size = n ^ 2 ∧
      (n : ℝ) ^ ((2 : ℝ) ^ (Real.log n / ((1 + ε) * Real.log (Real.log n)))) ≤
        (factCount B : ℝ) := by
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_kthPrimorial_factCount_ge hε)
  let k := max K N; let n := kthPrimorial k
  refine ⟨n, (le_max_right K N).trans (strictMono_kthPrimorial.id_le k),
    n • cycle n, ?_, hK k (le_max_left K N)⟩; rw [map_nsmul, smul_eq_mul, size_cycle, sq]

/-- Super-polynomial solutions: for every $\varepsilon > 0$, for infinitely many $n \in \mathbb{N}$
there exist sums of cycles $A, B$ with $|A| = n$, $|B| = n^2$, and
$\#\mathrm{sol}(A, B) \ge n^{2^{\frac{\ln n}{(1 + \varepsilon) \ln \ln n}}}$. -/
theorem frequently_exists_instance_size_sq_solCount_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in Filter.atTop, ∃ A B : CycleSum, A.size = n ∧ B.size = n ^ 2 ∧
      (n : ℝ) ^ ((2 : ℝ) ^ (Real.log n / ((1 + ε) * Real.log (Real.log n)))) ≤
        (solCount A B : ℝ) := by
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_kthPrimorial_irredSolCount_ge hε)
  let k := max K N; let n := kthPrimorial k
  refine ⟨n, (le_max_right K N).trans (strictMono_kthPrimorial.id_le k),
    cycle n, n • cycle n, size_cycle n, ?_, ?_⟩
  · rw [map_nsmul, smul_eq_mul, size_cycle, sq]
  · exact (hK k (le_max_left K N)).trans
      (by exact_mod_cast irredSolCount_le_solCount (cycle n) (n • cycle n))

end CycleSum

end Papers.arxiv_2504_11943
