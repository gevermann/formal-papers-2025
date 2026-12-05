module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.Granularity
public import Papers.arxiv_2501_12579.MPSAlgorithm
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.Perm.Partition

/-!
# Section 6.2: Cycle Tail Bounds, Quasipolynomial Column Algorithm, and Row Granularity

This module formalizes Section 6.2 (`main.tex:1016-1105`) of Bravyi–Gosset–Havlicek–Schatzki
(`arXiv:2501.12579`):

* Exact cycle-count generating function `∑_{g ∈ Sₙ} z^{c(g)} = ∏_{j=0}^{n-1} (z + j)`.
* **Fact 1 (`fact:cycles`, `main.tex:1040-1050`)**: upper tail bound on the cycle count `c(g)` of a
  uniformly random permutation `g ∈ Sₙ`.
* **Corollary 1 (`corol:eigen`, `main.tex:1051-1056`)**: `Pr[c(g) > B log n] ≤ 1 / n^100` for an
  explicit constant `B = 302` and all `n ≥ 2`.
* **Lemma 5 (`lemma:MNrule`, `main.tex:1025-1059`)**: classical quasipolynomial (`n^{O(log n)}`)
  Turing-machine algorithm `mpsCharAlgo` computing `χ_λ(g)` exactly on at least a `1 - 1 / n^100`
  fraction of permutations `g ∈ Sₙ`.
* **Lemma 6 (`lemma:row_granularity`, `main.tex:1070-1100`)**: the row sampling distribution
  `P_g(λ)` is granular whenever `c(g) ≤ A √n / log n`, proved unconditionally from an elementary
  exponential partition-number lower bound `|Ω_n| ≥ exp(A √n)` and `|E_g| ≤ n^{c(g)}`.

## Main results

* `sum_pow_numCycles`: cycle-count generating function on `Sₙ`.
* `fact_cycles`: **Fact 1 (`fact:cycles`)**.
* `corol_eigen`: **Corollary 1 (`corol:eigen`)**.
* `lemma_MNrule`: **Lemma 5 (`lemma:MNrule`)**.
* `card_partition_ge_exp_sqrt`, `centralizerSize_le_pow_numCycles`, `lemma_row_granularity`:
  **Lemma 6 (`lemma:row_granularity`)**.
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators
open Finset Turing.MultiTapeTM

/-! ### Part 1: Cycle-count generating function, Fact 1, and Corollary 1 -/

theorem numCycles_eq_natCard_orbitQuotient {n : ℕ} (g : Equiv.Perm (Fin n)) :
    numCycles g = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g)) := by
  classical
  rw [Nat.card_eq_fintype_card, numCycles_eq_card_parts, Equiv.Perm.card_parts_partition,
    Fintype.card_congr (Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints g),
    Fintype.card_sum, Equiv.Perm.card_subtype_apply_eq]
  congr 1
  rw [Equiv.Perm.cycleType_def, Multiset.card_map, Fintype.card_coe]
  rfl

private theorem sameCycle_zpow_iff_pow_fin {α : Type*} [Finite α] (σ : Equiv.Perm α) (x y : α) :
    σ.SameCycle x y ↔ ∃ m : ℕ, (σ ^ m) x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hmod : (k % (orderOf σ : ℤ)).toNat < orderOf σ := by
      have h1 : 0 ≤ k % (orderOf σ : ℤ) := Int.emod_nonneg k (by omega)
      have h2 : k % (orderOf σ : ℤ) < (orderOf σ : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    refine ⟨(k % (orderOf σ : ℤ)).toNat, ?_⟩
    have h1 : 0 ≤ k % (orderOf σ : ℤ) := Int.emod_nonneg k (by omega)
    have hz : ((k % (orderOf σ : ℤ)).toNat : ℤ) = k % (orderOf σ : ℤ) := Int.toNat_of_nonneg h1
    rw [← zpow_natCast, hz, zpow_mod_orderOf]
  · rintro ⟨m, rfl⟩
    exact ⟨(m : ℤ), by simp⟩

private theorem numCycles_decomposeFin_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    numCycles (Equiv.Perm.decomposeFin.symm (0, τ)) = numCycles τ + 1 := by
  classical
  let g : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, τ)
  have hg0 : g 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 τ
  have hgsucc (x : Fin n) : g x.succ = (τ x).succ := by
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hgpow0 (m : ℕ) : (g ^ m) 0 = 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hg0]
  have hgpow_succ (m : ℕ) (x : Fin n) : (g ^ m) x.succ = ((τ ^ m) x).succ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hgsucc]
  have hsc_zero (y : Fin (n + 1)) : g.SameCycle 0 y ↔ y = 0 := by
    rw [sameCycle_zpow_iff_pow_fin]
    constructor
    · rintro ⟨m, hm⟩; rw [hgpow0] at hm; exact hm.symm
    · rintro rfl; exact ⟨0, rfl⟩
  have hsc_succ (x y : Fin n) : g.SameCycle x.succ y.succ ↔ τ.SameCycle x y := by
    rw [sameCycle_zpow_iff_pow_fin, sameCycle_zpow_iff_pow_fin]
    constructor
    · rintro ⟨m, hm⟩; rw [hgpow_succ] at hm; exact ⟨m, Fin.succ_injective _ hm⟩
    · rintro ⟨m, hm⟩; exact ⟨m, by rw [hgpow_succ, hm]⟩
  let toSum : Fin (n + 1) → Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Fin.cases (Sum.inl ()) (fun x => Sum.inr (Quotient.mk _ x))
  have htoSum_resp : ∀ u v : Fin (n + 1), g.SameCycle u v → toSum u = toSum v := by
    intro u v
    refine Fin.cases ?_ (fun x => ?_) u
    · intro huv
      have hv : v = 0 := (hsc_zero v).mp huv
      subst hv; rfl
    · refine Fin.cases ?_ (fun y => ?_) v
      · intro huv
        exfalso
        have hx0 : x.succ = 0 := (hsc_zero x.succ).mp huv.symm
        exact Fin.succ_ne_zero x hx0
      · intro huv
        simp only [toSum, Fin.cases_succ]
        congr 1
        exact Quotient.sound ((hsc_succ x y).mp huv)
  let fwd : Quotient (Equiv.Perm.SameCycle.setoid g) →
      Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Quotient.lift toSum htoSum_resp
  let bwd : Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ) →
      Quotient (Equiv.Perm.SameCycle.setoid g)
    | Sum.inl () => Quotient.mk _ 0
    | Sum.inr q =>
        Quotient.lift (fun x : Fin n => Quotient.mk (Equiv.Perm.SameCycle.setoid g) x.succ)
          (fun x y hxy => Quotient.sound ((hsc_succ x y).mpr hxy)) q
  let e : Quotient (Equiv.Perm.SameCycle.setoid g) ≃
      Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun q => Quotient.inductionOn q fun u => by
        refine Fin.cases ?_ (fun x => ?_) u
        · rfl
        · rfl
      right_inv := fun s => by
        rcases s with ⟨⟩ | q
        · rfl
        · exact Quotient.inductionOn q fun x => rfl }
  rw [numCycles_eq_natCard_orbitQuotient g, numCycles_eq_natCard_orbitQuotient τ,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit, add_comm]

private theorem numCycles_decomposeFin_succ {n : ℕ} (k : Fin n) (τ : Equiv.Perm (Fin n)) :
    numCycles (Equiv.Perm.decomposeFin.symm (k.succ, τ)) = numCycles τ := by
  classical
  let g : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (k.succ, τ)
  let r : Fin (n + 1) → Fin n := Fin.cases k id
  have hr0 : r 0 = k := rfl
  have hrsucc (x : Fin n) : r x.succ = x := rfl
  have hg0 : g 0 = k.succ := Equiv.Perm.decomposeFin_symm_apply_zero k.succ τ
  have hrg (u : Fin (n + 1)) : τ.SameCycle (r u) (r (g u)) := by
    refine Fin.cases ?_ (fun x => ?_) u
    · rw [hg0, hr0, hrsucc]
    · rw [Equiv.Perm.decomposeFin_symm_apply_succ, hrsucc]
      by_cases hkx : τ x = k
      · rw [hkx, Equiv.swap_apply_right, hr0]
        exact ⟨1, by simp [hkx]⟩
      · have hne1 : (τ x).succ ≠ 0 := Fin.succ_ne_zero _
        have hne2 : (τ x).succ ≠ k.succ := fun h => hkx (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hrsucc]
        exact ⟨1, by simp⟩
  have hrg_pow (m : ℕ) (u : Fin (n + 1)) : τ.SameCycle (r u) (r ((g ^ m) u)) := by
    induction m with
    | zero => simp only [pow_zero, Equiv.Perm.coe_one, id_eq]; exact .refl τ _
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hrg ((g ^ m) u))
  have hsc_r {u v : Fin (n + 1)} (h : g.SameCycle u v) : τ.SameCycle (r u) (r v) := by
    rcases (sameCycle_zpow_iff_pow_fin g u v).mp h with ⟨m, rfl⟩
    exact hrg_pow m u
  have hgs_step (x : Fin n) : g.SameCycle x.succ (τ x).succ := by
    by_cases hkx : τ x = k
    · have h1 : g x.succ = 0 := by
        rw [Equiv.Perm.decomposeFin_symm_apply_succ, hkx, Equiv.swap_apply_right]
      have h2 : (g ^ 2) x.succ = (τ x).succ := by
        rw [pow_two, Equiv.Perm.mul_apply, h1, hg0, hkx]
      exact ⟨2, by simpa using h2⟩
    · have h1 : g x.succ = (τ x).succ := by
        rw [Equiv.Perm.decomposeFin_symm_apply_succ]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => hkx (Fin.succ_injective _ h))
      exact ⟨1, by simpa using h1⟩
  have hgs_pow (m : ℕ) (x : Fin n) : g.SameCycle x.succ ((τ ^ m) x).succ := by
    induction m with
    | zero => simp only [pow_zero, Equiv.Perm.coe_one, id_eq]; exact .refl g _
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hgs_step ((τ ^ m) x))
  have hsc_succ {x y : Fin n} (h : τ.SameCycle x y) : g.SameCycle x.succ y.succ := by
    rcases (sameCycle_zpow_iff_pow_fin τ x y).mp h with ⟨m, rfl⟩
    exact hgs_pow m x
  let e : Quotient (Equiv.Perm.SameCycle.setoid g) ≃ Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    { toFun := Quotient.lift (fun u => Quotient.mk _ (r u)) (fun _ _ h => Quotient.sound (hsc_r h))
      invFun := Quotient.lift (fun x => Quotient.mk _ x.succ)
        (fun _ _ h => Quotient.sound (hsc_succ h))
      left_inv := fun q => Quotient.inductionOn q fun u => by
        refine Fin.cases ?_ (fun x => ?_) u
        · have h0k : g.SameCycle 0 k.succ := ⟨1, by simpa using hg0⟩
          exact Quotient.sound h0k.symm
        · rfl
      right_inv := fun q => Quotient.inductionOn q fun x => rfl }
  rw [numCycles_eq_natCard_orbitQuotient g, numCycles_eq_natCard_orbitQuotient τ,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr e]

/-- **Cycle-count generating function**: `∑_{g ∈ Sₙ} z^{c(g)} = ∏_{j=0}^{n-1} (z + j)`. -/
theorem sum_pow_numCycles (n : ℕ) (z : ℝ) :
    ∑ g : Equiv.Perm (Fin n), z ^ numCycles g = ∏ j ∈ Finset.range n, (z + (j : ℝ)) := by
  induction n with
  | zero =>
    have h1 : (1 : Equiv.Perm (Fin 0)).partition.parts = 0 :=
      Equiv.Perm.parts_partition_of_isEmpty 1
    have h0 : numCycles (1 : Equiv.Perm (Fin 0)) = 0 := by
      rw [numCycles_eq_card_parts, h1]; rfl
    simp [h0]
  | succ m ih =>
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have hzero :
        (∑ τ : Equiv.Perm (Fin m), z ^ numCycles (Equiv.Perm.decomposeFin.symm (0, τ))) =
          z * ∑ τ : Equiv.Perm (Fin m), z ^ numCycles τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [numCycles_decomposeFin_zero, pow_succ']
    have hsucc :
        (∑ k : Fin m, ∑ τ : Equiv.Perm (Fin m),
            z ^ numCycles (Equiv.Perm.decomposeFin.symm (k.succ, τ))) =
          (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), z ^ numCycles τ := by
      have hconst : ∀ k : Fin m,
          (∑ τ : Equiv.Perm (Fin m), z ^ numCycles (Equiv.Perm.decomposeFin.symm (k.succ, τ))) =
            ∑ τ : Equiv.Perm (Fin m), z ^ numCycles τ := fun k =>
        Finset.sum_congr rfl fun τ _ => by rw [numCycles_decomposeFin_succ]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hzero, hsucc, ← add_mul, ih, Finset.prod_range_succ, mul_comm]

private theorem harmonic_cast_eq_sum_range (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ Finset.range n, ((j + 1 : ℝ))⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  have hshift :
      ∑ i ∈ Finset.Icc 1 n, ((i : ℝ))⁻¹ = ∑ j ∈ Finset.range n, ((j + 1 : ℝ))⁻¹ := by
    refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
    · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr (by omega)
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro j _; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
        have h1 : i - 1 + 1 = i := by omega
        exact_mod_cast h1
      rw [this]
  exact hshift

private theorem factorial_eq_prod_range_add_one (n : ℕ) :
    (n.factorial : ℝ) = ∏ j ∈ Finset.range n, ((j + 1 : ℝ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
    push_cast
    rfl

private theorem avg_pow_numCycles_le (n : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (∑ g : Equiv.Perm (Fin n), ℓ ^ numCycles g) / (n.factorial : ℝ) ≤
      Real.exp ((ℓ - 1) * (harmonic n : ℝ)) := by
  rw [sum_pow_numCycles, factorial_eq_prod_range_add_one, ← Finset.prod_div_distrib,
    harmonic_cast_eq_sum_range, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hrew : (ℓ + (j : ℝ)) / ((j : ℝ) + 1) = (ℓ - 1) * ((j : ℝ) + 1)⁻¹ + 1 := by
    field_simp [hj_pos.ne']
    ring
  rw [hrew]
  exact Real.add_one_le_exp _

/-- **Fact 1 (`fact:cycles`, `main.tex:1040-1050`)**: for a uniformly random permutation `g ∈ Sₙ`
and every `ℓ ≥ 1`,
`Pr[c(g) ≥ 1 + ℓ H_n] ≤ 2 exp(1 - (ℓ log ℓ - ℓ + 1) H_n)`. -/
theorem fact_cycles (n : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
        1 + ℓ * (harmonic n : ℝ) ≤ (numCycles g : ℝ)).card : ℝ) / (n.factorial : ℝ) ≤
      2 * Real.exp (1 - (ℓ * Real.log ℓ - ℓ + 1) * (harmonic n : ℝ)) := by
  set S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun g => 1 + ℓ * (harmonic n : ℝ) ≤ (numCycles g : ℝ)
  have hℓ_pos : (0 : ℝ) < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmarkov :
      (S.card : ℝ) * Real.exp (ℓ * Real.log ℓ * (harmonic n : ℝ)) ≤
        ∑ g : Equiv.Perm (Fin n), ℓ ^ numCycles g := by
    calc (S.card : ℝ) * Real.exp (ℓ * Real.log ℓ * (harmonic n : ℝ))
        = ∑ _g ∈ S, Real.exp (ℓ * Real.log ℓ * (harmonic n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ S, ℓ ^ numCycles g := by
            refine Finset.sum_le_sum fun g hg => ?_
            have hge : 1 + ℓ * (harmonic n : ℝ) ≤ (numCycles g : ℝ) := (Finset.mem_filter.mp hg).2
            have hrpow : ℓ ^ (1 + ℓ * (harmonic n : ℝ)) ≤ ℓ ^ (numCycles g : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hℓ hge
            rw [Real.rpow_natCast] at hrpow
            have hexp_le : Real.exp (ℓ * Real.log ℓ * (harmonic n : ℝ)) ≤
                ℓ ^ (1 + ℓ * (harmonic n : ℝ)) := by
              rw [Real.rpow_def_of_pos hℓ_pos, mul_add, mul_one, Real.exp_add, Real.exp_log hℓ_pos]
              have h1 : 1 * Real.exp (Real.log ℓ * (ℓ * (harmonic n : ℝ))) ≤
                  ℓ * Real.exp (Real.log ℓ * (ℓ * (harmonic n : ℝ))) :=
                mul_le_mul_of_nonneg_right hℓ (Real.exp_pos _).le
              rw [one_mul] at h1
              have hcomm : ℓ * Real.log ℓ * (harmonic n : ℝ) =
                  Real.log ℓ * (ℓ * (harmonic n : ℝ)) := by ring
              rwa [hcomm]
            exact hexp_le.trans hrpow
      _ ≤ ∑ g : Equiv.Perm (Fin n), ℓ ^ numCycles g :=
            Finset.sum_le_univ_sum_of_nonneg fun g => by positivity
  have hbound :
      (S.card : ℝ) / (n.factorial : ℝ) ≤
        Real.exp (-((ℓ * Real.log ℓ - ℓ + 1) * (harmonic n : ℝ))) := by
    have h1 :
        (S.card : ℝ) / (n.factorial : ℝ) * Real.exp (ℓ * Real.log ℓ * (harmonic n : ℝ)) ≤
          Real.exp ((ℓ - 1) * (harmonic n : ℝ)) := by
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hmarkov hfac_pos.le).trans (avg_pow_numCycles_le n hℓ)
    have h2 :
        (S.card : ℝ) / (n.factorial : ℝ) ≤
          Real.exp ((ℓ - 1) * (harmonic n : ℝ)) / Real.exp (ℓ * Real.log ℓ * (harmonic n : ℝ)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr h1
    rw [← Real.exp_sub] at h2
    have heq : (ℓ - 1) * (harmonic n : ℝ) - ℓ * Real.log ℓ * (harmonic n : ℝ) =
        -((ℓ * Real.log ℓ - ℓ + 1) * (harmonic n : ℝ)) := by ring
    rwa [heq] at h2
  have h2e : (1 : ℝ) ≤ 2 * Real.exp 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  calc (S.card : ℝ) / (n.factorial : ℝ)
      ≤ 1 * Real.exp (-((ℓ * Real.log ℓ - ℓ + 1) * (harmonic n : ℝ))) := by
          simpa using hbound
    _ ≤ (2 * Real.exp 1) * Real.exp (-((ℓ * Real.log ℓ - ℓ + 1) * (harmonic n : ℝ))) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = 2 * Real.exp (1 - (ℓ * Real.log ℓ - ℓ + 1) * (harmonic n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2

/-- **Corollary 1 (`corol:eigen`, `main.tex:1051-1056`)**: with explicit constant `B = 302`, for
every `n ≥ 2` the fraction of permutations `g ∈ Sₙ` with `c(g) > 302 log n` is at most
`1 / n^100`. -/
theorem corol_eigen_explicit {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
        302 * Real.log (n : ℝ) < (numCycles g : ℝ)).card : ℝ) / (n.factorial : ℝ) ≤
      1 / (n : ℝ) ^ 100 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2)]
  have hlogn_gt : (1 : ℝ) / 2 < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) hnR)
  have hH_upper : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  have hH_lower : Real.log (n : ℝ) ≤ (harmonic n : ℝ) := by
    have h1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ (harmonic n : ℝ) := log_add_one_le_harmonic n
    have h2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by push_cast; linarith)
    exact h2.trans h1
  have hthresh : 1 + (100 : ℝ) * (harmonic n : ℝ) ≤ 302 * Real.log (n : ℝ) := by linarith
  have hsub :
      (Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
          302 * Real.log (n : ℝ) < (numCycles g : ℝ)) ⊆
        (Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
          1 + (100 : ℝ) * (harmonic n : ℝ) ≤ (numCycles g : ℝ)) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    linarith
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hstep1 :
      ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
          302 * Real.log (n : ℝ) < (numCycles g : ℝ)).card : ℝ) / (n.factorial : ℝ) ≤
        2 * Real.exp (1 - ((100 : ℝ) * Real.log 100 - 100 + 1) * (harmonic n : ℝ)) := by
    have hcard :
        ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
            302 * Real.log (n : ℝ) < (numCycles g : ℝ)).card : ℝ) ≤
          ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
            1 + (100 : ℝ) * (harmonic n : ℝ) ≤ (numCycles g : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (div_le_div_of_nonneg_right hcard hfac_pos.le).trans
      (fact_cycles n (by norm_num : (1 : ℝ) ≤ 100))
  have hlog100 : (4 : ℝ) < Real.log 100 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100)]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have h3 : Real.exp 1 ^ 4 < (3 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he_lt3 (Real.exp_pos 1).le (by norm_num)
    norm_num at h3
    linarith
  have hcoeff : (301 : ℝ) ≤ (100 : ℝ) * Real.log 100 - 100 + 1 := by linarith
  have hexp_le :
      1 - ((100 : ℝ) * Real.log 100 - 100 + 1) * (harmonic n : ℝ) ≤
        1 - 301 * Real.log (n : ℝ) := by
    have hprod : 301 * Real.log (n : ℝ) ≤
        ((100 : ℝ) * Real.log 100 - 100 + 1) * (harmonic n : ℝ) :=
      mul_le_mul hcoeff hH_lower (by linarith) (by linarith)
    linarith
  have h2e_le : 2 * Real.exp 1 ≤ (n : ℝ) ^ 201 := by
    have h23 : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hnR 3
    have hn3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 201 :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ)) (by norm_num)
    norm_num at h23
    linarith
  have hn201 : (n : ℝ) ^ 201 = Real.exp (201 * Real.log (n : ℝ)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos]; norm_cast
  have hn100 : 1 / (n : ℝ) ^ 100 = Real.exp (-(100 * Real.log (n : ℝ))) := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hn_pos, one_div]; norm_cast
  calc ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
          302 * Real.log (n : ℝ) < (numCycles g : ℝ)).card : ℝ) / (n.factorial : ℝ)
      ≤ 2 * Real.exp (1 - ((100 : ℝ) * Real.log 100 - 100 + 1) * (harmonic n : ℝ)) := hstep1
    _ ≤ 2 * Real.exp (1 - 301 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
    _ = (2 * Real.exp 1) * Real.exp (-(301 * Real.log (n : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ (n : ℝ) ^ 201 * Real.exp (-(301 * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h2e_le (Real.exp_pos _).le
    _ = Real.exp (201 * Real.log (n : ℝ) + -(301 * Real.log (n : ℝ))) := by
          rw [hn201, ← Real.exp_add]
    _ = 1 / (n : ℝ) ^ 100 := by
          rw [hn100]; congr 1; ring

/-- **Corollary 1 (`corol:eigen`, `main.tex:1051-1056`)**: existential form stating that there
exists `B > 0` such that for all `n ≥ 2` at most a `1 / n^100` fraction of permutations in `Sₙ`
have more than `B log n` cycles. -/
theorem corol_eigen :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 2 ≤ n →
      ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
          B * Real.log (n : ℝ) < (numCycles g : ℝ)).card : ℝ) / (n.factorial : ℝ) ≤
        1 / (n : ℝ) ^ 100 :=
  ⟨302, by norm_num, fun _ hn => corol_eigen_explicit hn⟩

/-! ### Part 2: Lemma 5 (`lemma:MNrule`) — Classical Quasipolynomial Character Algorithm -/

/-- **Lemma 5 (`lemma:MNrule`, `main.tex:1025-1059`)**: there exists a classical multi-tape Turing
machine algorithm `k` (`mpsCharAlgo`) taking `(λ, g)` (`encCharInput`) and outputting an integer
(`encIntBin`) such that:
1. `k` runs in quasipolynomial time and space
   `T(a) ≤ (n + 2)^{K (⌊log₂(n + 2)⌋ + 1)} = n^{O(log n)}`.
2. For every `n ≥ 2` and every irrep `λ ⊢ n`, `k(λ, g) = χ_λ(g)` for at least a `1 - 1 / n^100`
   fraction of permutations `g ∈ Sₙ`. -/
theorem lemma_MNrule :
    ∃ (k : List ℕ × List ℕ → ℤ) (T : List ℕ × List ℕ → ℕ) (K : ℕ),
      ComputableInO k encCharInput encIntBin T T ∧
        (∀ {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)),
          T (partList lam, permList g) ≤ (n + 2) ^ (K * (Nat.log 2 (n + 2) + 1))) ∧
        (∀ (n : ℕ), 2 ≤ n → ∀ (lam : n.Partition),
          ((Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
              k (partList lam, permList g) = TauCeti.spechtChar lam g).card : ℝ) /
              (n.factorial : ℝ) ≥
            1 - 1 / (n : ℝ) ^ 100) := by
  obtain ⟨T, K, hO, _, hTvalid⟩ := mpsCharAlgo_computableInO_quasipoly
  refine ⟨mpsCharAlgo, T, K, hO, hTvalid, fun n hn lam => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_one_gt_d9]
  have hlogn_le : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hlt_nat : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hlt_R : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt_nat
    calc Real.log (n : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_le_log hn_pos hlt_R.le
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_lt1.le (by positivity)
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_one _
  have hthresh_le : 302 * Real.log (n : ℝ) ≤ (cycleThreshold n : ℝ) := by
    rw [cycleThreshold_eq]
    push_cast at hlogn_le ⊢
    linarith
  let Good : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun g => mpsCharAlgo (partList lam, permList g) = TauCeti.spechtChar lam g
  let Bad : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun g => 302 * Real.log (n : ℝ) < (numCycles g : ℝ)
  have hsub : Goodᶜ ⊆ Bad := by
    intro g hg
    simp only [Good, Bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    by_contra hle
    push Not at hle
    have hc_le : numCycles g ≤ cycleThreshold n := by
      have : (numCycles g : ℝ) ≤ (cycleThreshold n : ℝ) := hle.trans hthresh_le
      exact_mod_cast this
    exact hg (mpsCharAlgo_eq_spechtChar lam g hc_le)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hbad_le : (Goodᶜ.card : ℝ) / (n.factorial : ℝ) ≤ 1 / (n : ℝ) ^ 100 := by
    have hcard : (Goodᶜ.card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact (div_le_div_of_nonneg_right hcard hfac_pos.le).trans (corol_eigen_explicit hn)
  have htot : (Good.card : ℝ) + (Goodᶜ.card : ℝ) = (n.factorial : ℝ) := by
    have hnat : Good.card + Goodᶜ.card = Fintype.card (Equiv.Perm (Fin n)) :=
      Finset.card_add_card_compl Good
    rw [Fintype.card_perm, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hfrac : (Good.card : ℝ) / (n.factorial : ℝ) + (Goodᶜ.card : ℝ) / (n.factorial : ℝ) = 1 := by
    rw [← add_div, htot, div_self hfac_pos.ne']
  linarith

/-! ### Part 3: Lemma 6 (`lemma:row_granularity`) — Granularity for Row Sampling -/

/-- Elementary exponential lower bound on the number of integer partitions:
for `A = log 2 / 8 > 0` and all `n ≥ 2`, `exp(A √n) ≤ p(n) = |Ω_n|`. -/
theorem card_partition_ge_exp_sqrt :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), 2 ≤ n →
      Real.exp (A * Real.sqrt (n : ℝ)) ≤ (Fintype.card (n.Partition) : ℝ) := by
  refine ⟨Real.log 2 / 8, by positivity, fun n hn => ?_⟩
  by_cases h16 : n < 16
  · -- For `2 ≤ n < 16`, `|Ω_n| ≥ 2` while `exp((log 2 / 8) √n) < exp(log 2 / 2) < 2`.
    let p1 : n.Partition :=
      { parts := {n}
        parts_pos := fun hx => by
          rw [Multiset.mem_singleton] at hx
          omega
        parts_sum := by simp }
    let p2 : n.Partition :=
      { parts := Multiset.replicate n 1
        parts_pos := fun hx => by
          rw [(Multiset.mem_replicate.mp hx).2]
          omega
        parts_sum := by simp }
    have hne : p1 ≠ p2 := by
      intro h
      have hcard := congrArg (fun p : n.Partition => p.parts.card) h
      simp [p1, p2] at hcard
      omega
    have hcard_ge2 : (2 : ℝ) ≤ (Fintype.card (n.Partition) : ℝ) := by
      have h2 : 2 ≤ Fintype.card (n.Partition) := by
        have hpair : ({p1, p2} : Finset n.Partition).card ≤ Fintype.card (n.Partition) :=
          Finset.card_le_univ _
        rw [Finset.card_pair hne] at hpair
        exact hpair
      exact_mod_cast h2
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) ≤ 16 := by exact_mod_cast h16.le
      linarith
    have hexp_le2 : Real.exp (Real.log 2 / 8 * Real.sqrt (n : ℝ)) ≤ 2 := by
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have harg : Real.log 2 / 8 * Real.sqrt (n : ℝ) ≤ Real.log 2 := by nlinarith
      calc Real.exp (Real.log 2 / 8 * Real.sqrt (n : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr harg
        _ = 2 := Real.exp_log (by norm_num)
    exact hexp_le2.trans hcard_ge2
  · -- For `n ≥ 16`, map subsets `S ⊆ {1, ..., ⌊√(n/4)⌋}` injectively into `n.Partition`
    -- by adjoining the strictly larger remainder part `n - ∑_{x ∈ S} x > k`.
    have hn16 : 16 ≤ n := not_lt.mp h16
    set k := Nat.sqrt (n / 4)
    have hk_ge2 : 2 ≤ k := by
      rw [Nat.le_sqrt]
      omega
    have hk_sq_le : k * k ≤ n / 4 := Nat.sqrt_le (n / 4)
    have hlt_succ : n / 4 < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n / 4)
    have hsum_Icc : (Finset.Icc 1 k).sum id ≤ k * (k + 1) / 2 := by
      have hnat : ∀ m : ℕ, 2 * (Finset.Icc 1 m).sum id = m * (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ r ih =>
          have hsub : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp), id_eq, mul_add, ih]
          ring
      have hk_eq := hnat k
      omega
    have hbound_k : k * (k + 1) / 2 + k < n := by
      have h1 : k * (k + 1) + 2 * k ≤ 3 * (k * k) := by nlinarith
      have h2 : 4 * (k * k) ≤ n := by omega
      have h3 : 0 < k * k := by nlinarith
      omega
    let f : {S : Finset ℕ // S ∈ (Finset.Icc 1 k).powerset} → n.Partition := fun S =>
      have hSsub : S.1 ⊆ Finset.Icc 1 k := Finset.mem_powerset.mp S.2
      let rem := n - S.1.sum id
      { parts := rem ::ₘ S.1.val
        parts_pos := fun {x} hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hxS
          · have hSle : S.1.sum id ≤ k * (k + 1) / 2 :=
              (Finset.sum_le_sum_of_subset hSsub).trans hsum_Icc
            omega
          · exact (Finset.mem_Icc.mp (hSsub hxS)).1
        parts_sum := by
          have hSle : S.1.sum id ≤ k * (k + 1) / 2 :=
            (Finset.sum_le_sum_of_subset hSsub).trans hsum_Icc
          have hval : S.1.val.sum = S.1.sum id := by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_id]
          rw [Multiset.sum_cons, hval]
          omega }
    have hf_inj : Function.Injective f := by
      intro S₁ S₂ hEq
      have hparts : (f S₁).parts = (f S₂).parts := congrArg Nat.Partition.parts hEq
      have hfilt : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 k).powerset},
          (f S).parts.filter (· ≤ k) = S.1.val := by
        intro S
        have hSsub : S.1 ⊆ Finset.Icc 1 k := Finset.mem_powerset.mp S.2
        have hSle : S.1.sum id ≤ k * (k + 1) / 2 :=
          (Finset.sum_le_sum_of_subset hSsub).trans hsum_Icc
        have hgt : ¬(n - S.1.sum id ≤ k) := by omega
        dsimp only [f]
        rw [Multiset.filter_cons_of_neg (p := fun x => x ≤ k) (s := S.1.val) hgt]
        exact Multiset.filter_eq_self.mpr fun x hx => (Finset.mem_Icc.mp (hSsub hx)).2
      have hval_eq : S₁.1.val = S₂.1.val := by
        rw [← hfilt S₁, hparts, hfilt S₂]
      exact Subtype.ext (Finset.val_injective hval_eq)
    have hcard_pow : 2 ^ k ≤ Fintype.card (n.Partition) := by
      have h1 := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Finset.card_powerset, Nat.card_Icc] at h1
      simpa using h1
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 8 * (k : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hnat : n ≤ 64 * (k * k) := by
        have h1 : (k + 1) * (k + 1) ≤ 4 * (k * k) := by nlinarith
        omega
      have hR : (n : ℝ) ≤ 64 * ((k : ℝ) * (k : ℝ)) := by exact_mod_cast hnat
      linarith
    have harg : Real.log 2 / 8 * Real.sqrt (n : ℝ) ≤ (k : ℝ) * Real.log 2 := by
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    calc Real.exp (Real.log 2 / 8 * Real.sqrt (n : ℝ))
        ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr harg
      _ = (2 : ℝ) ^ k := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      _ ≤ (Fintype.card (n.Partition) : ℝ) := by exact_mod_cast hcard_pow

private theorem nat_factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (r + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ r) r))

/-- Centralizer size upper bound `|E_g| ≤ n^{c(g)}` (`main.tex:1091-1097`). -/
theorem centralizerSize_le_pow_numCycles {n : ℕ} (g : Equiv.Perm (Fin n)) :
    centralizerSize g ≤ n ^ numCycles g := by
  rw [centralizerSize_eq_prod_Icc]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 n,
      (g.partition.parts.count ℓ).factorial * ℓ ^ (g.partition.parts.count ℓ) ≤
        n ^ (g.partition.parts.count ℓ) := by
    intro ℓ _
    set a := g.partition.parts.count ℓ
    have ha_le : a * ℓ ≤ n := by
      have hrep : Multiset.replicate a ℓ ≤ g.partition.parts :=
        Multiset.le_iff_count.mpr fun x => by
          by_cases hx : x = ℓ
          · subst hx; simp [a]
          · simp [Multiset.count_replicate, Ne.symm hx]
      rcases Multiset.le_iff_exists_add.mp hrep with ⟨t, ht⟩
      have hsum : (Multiset.replicate a ℓ).sum ≤ g.partition.parts.sum := by
        rw [ht, Multiset.sum_add]
        exact Nat.le_add_right _ _
      simp only [Multiset.sum_replicate, smul_eq_mul] at hsum
      have htot : g.partition.parts.sum = n := by
        simpa [Fintype.card_fin] using g.partition.parts_sum
      omega
    calc a.factorial * ℓ ^ a
        ≤ a ^ a * ℓ ^ a := Nat.mul_le_mul_right _ (nat_factorial_le_pow_self a)
      _ = (a * ℓ) ^ a := (Nat.mul_pow a ℓ a).symm
      _ ≤ n ^ a := Nat.pow_le_pow_left ha_le a
  have hsum_counts : ∑ ℓ ∈ Finset.Icc 1 n, g.partition.parts.count ℓ = numCycles g := by
    rw [numCycles_eq_card_parts]
    have hsub : g.partition.parts.toFinset ⊆ Finset.Icc 1 n := by
      intro ℓ hℓ
      rw [Multiset.mem_toFinset] at hℓ
      have hle : ℓ ≤ n := by simpa [Fintype.card_fin] using g.partition.le_of_mem_parts hℓ
      exact Finset.mem_Icc.mpr ⟨g.partition.parts_pos hℓ, hle⟩
    rw [← Finset.sum_subset hsub (fun ℓ _ hnot =>
      Multiset.count_eq_zero.mpr (by rwa [Multiset.mem_toFinset] at hnot))]
    exact Multiset.toFinset_sum_count_eq g.partition.parts
  calc ∏ ℓ ∈ Finset.Icc 1 n,
          (g.partition.parts.count ℓ).factorial * ℓ ^ (g.partition.parts.count ℓ)
      ≤ ∏ ℓ ∈ Finset.Icc 1 n, n ^ (g.partition.parts.count ℓ) :=
          Finset.prod_le_prod hterm
    _ = n ^ (∑ ℓ ∈ Finset.Icc 1 n, g.partition.parts.count ℓ) :=
          Finset.prod_pow_eq_pow_sum _ _ _
    _ = n ^ numCycles g := by rw [hsum_counts]

/-- **Lemma 6 (`lemma:row_granularity`, `main.tex:1070-1100`)**: there exists a universal constant
`A > 0` such that for every `n ≥ 2` and every permutation `g ∈ Sₙ` with at most `A √n / log n`
cycles, the row sampling distribution `P_g(λ) = |χ_λ(g)|² / |E_g|` on `Ω_n` is granular. -/
theorem lemma_row_granularity :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (g : Equiv.Perm (Fin n)),
      (numCycles g : ℝ) ≤ A * Real.sqrt (n : ℝ) / Real.log (n : ℝ) →
      IsGranular (rowSamplingPMF g) := by
  obtain ⟨A, hA_pos, hpart⟩ := card_partition_ge_exp_sqrt
  refine ⟨A, hA_pos, fun n hn g hc => ?_⟩
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hcent_pos : (0 : ℝ) < (centralizerSize g : ℝ) := Nat.cast_pos.mpr (centralizerSize_pos g)
  have hcard_ge : (centralizerSize g : ℝ) ≤ (Fintype.card (n.Partition) : ℝ) := by
    have hpow : (centralizerSize g : ℝ) ≤ (n : ℝ) ^ numCycles g := by
      exact_mod_cast centralizerSize_le_pow_numCycles g
    have hmul : (numCycles g : ℝ) * Real.log (n : ℝ) ≤ A * Real.sqrt (n : ℝ) :=
      (le_div_iff₀ hlog_pos).mp hc
    calc (centralizerSize g : ℝ)
        ≤ (n : ℝ) ^ numCycles g := hpow
      _ = Real.exp ((numCycles g : ℝ) * Real.log (n : ℝ)) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
      _ ≤ Real.exp (A * Real.sqrt (n : ℝ)) := Real.exp_le_exp.mpr hmul
      _ ≤ (Fintype.card (n.Partition) : ℝ) := hpart n hn
  let γ : ℝ := (Fintype.card (n.Partition) : ℝ) / (centralizerSize g : ℝ)
  have hγ1 : 1 ≤ γ := (one_le_div hcent_pos).mpr hcard_ge
  rw [isGranular_iff]
  refine ⟨γ, (isGranularWith_iff _ _).mpr ⟨hγ1, fun lam => ⟨(TauCeti.spechtChar lam g) ^ 2, ?_⟩⟩⟩
  rw [rowSamplingPMF_apply_toReal]
  have hcard_ne : (Fintype.card (n.Partition) : ℝ) ≠ 0 := by linarith
  dsimp only [γ]
  push_cast
  field_simp [hcent_pos.ne', hcard_ne]

/-- Small-`n` complement to Lemma 6: for `n ≤ 1`, `|Ω_n| = |E_g| = 1`, so `rowSamplingPMF g` is
unconditionally granular with `γ = 1`. -/
theorem rowSamplingPMF_isGranular_of_le_one {n : ℕ} (hn : n ≤ 1) (g : Equiv.Perm (Fin n)) :
    IsGranular (rowSamplingPMF g) := by
  have hcent_pos : (0 : ℝ) < (centralizerSize g : ℝ) := Nat.cast_pos.mpr (centralizerSize_pos g)
  have hcent_le1 : centralizerSize g ≤ 1 := by
    have h := centralizerSize_le_pow_numCycles g
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · have h1 : g.partition.parts = 0 := Equiv.Perm.parts_partition_of_isEmpty g
      have h0 : numCycles g = 0 := by rw [numCycles_eq_card_parts, h1]; rfl
      simpa [h0] using h
    · simpa using h
  have hcent_eq1 : centralizerSize g = 1 := le_antisymm hcent_le1 (centralizerSize_pos g)
  have hcard_pos : 1 ≤ Fintype.card (n.Partition) := by
    have : Nonempty (n.Partition) := ⟨Nat.Partition.indiscrete n⟩
    exact Fintype.card_pos
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card (n.Partition) : ℝ) := by exact_mod_cast hcard_pos
  let γ : ℝ := (Fintype.card (n.Partition) : ℝ)
  rw [isGranular_iff]
  refine ⟨γ, (isGranularWith_iff _ _).mpr ⟨hcard_ge, fun lam =>
    ⟨(TauCeti.spechtChar lam g) ^ 2, ?_⟩⟩⟩
  rw [rowSamplingPMF_apply_toReal, hcent_eq1]
  have hcard_ne : (Fintype.card (n.Partition) : ℝ) ≠ 0 := by linarith
  dsimp only [γ]
  push_cast
  field_simp [hcard_ne]

end Papers.arxiv_2501_12579
