module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries

/-!
# Periodic Ising Hamiltonian, Full-Line Equivalence, and Periodicity Scaling

This module formalizes the periodic one-dimensional spin Hamiltonian with nearest-neighbor
ferromagnetic coupling `J > 0` and long-range antiferromagnetic interaction `|i - j| ^ (-p)`
(`p > 1`), together with spin-flip/translation invariance, the full-line integer-sum
equivalence, and periodic extension multiplicativity `E_{MN}(σ) = M E_N(σ)`.

## Main declarations

* `energyFer`, `energyAF`, `energy`: nearest-neighbor ferromagnetic, long-range
  antiferromagnetic, and total periodic Hamiltonians on `ZMod N → Bool` using
  `ProbabilityTheory.isingSpin`.
* `energy_not`, `energy_xor`, `energy_translate`, `energy_cast_eq`: spin-flip invariance,
  translation invariance, and cast invariance.
* `energy_eq_full_int_sum`: equivalence with the full-line integer interaction sum.
* `periodicExtend`, `energy_mul`: periodic extension to `ZMod (M * N)` and multiplicativity.

## Source correspondence

* Compiled lines 178–228 of `BraCar.tex` (`arXiv:2503.16230v1`):
  equation `(1)`, display lines 213–218, and equation `(5)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open ProbabilityTheory

/-! ### Spin helpers -/

/-- Multiplying an Ising spin value by itself gives `1`. -/
theorem isingSpin_mul_self (b : Bool) : isingSpin b * isingSpin b = 1 := by
  cases b <;> simp

/-- Exclusive-or with a flip `s` multiplies the Ising spin value by `-1` or `1`. -/
theorem isingSpin_xor (s b : Bool) :
    isingSpin (Bool.xor s b) = (if s then -1 else 1) * isingSpin b := by
  cases s <;> cases b <;> simp

/-! ### Periodic Ising Hamiltonians -/

/-- Nearest-neighbor ferromagnetic energy on `ZMod N` with coupling `J`. Returns `0` for `N = 0`. -/
noncomputable def energyFer : (N : ℕ) → ℝ → (ZMod N → Bool) → ℝ
  | 0, _, _ => 0
  | n + 1, J, σ => -J * ∑ i : ZMod (n + 1), isingSpin (σ i) * isingSpin (σ (i + 1))

/-- Zero-length simplification for `energyFer`. -/
@[simp] theorem energyFer_zero (J : ℝ) (σ : ZMod 0 → Bool) :
    energyFer 0 J σ = 0 := by rfl

/-- Unfolding lemma for `energyFer` when `N ≠ 0`. -/
theorem energyFer_def (N : ℕ) [NeZero N] (J : ℝ) (σ : ZMod N → Bool) :
    energyFer N J σ = -J * ∑ i : ZMod N, isingSpin (σ i) * isingSpin (σ (i + 1)) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- Long-range antiferromagnetic energy on `ZMod N` with power-law exponent `p`.
Returns `0` for `N = 0`. -/
noncomputable def energyAF : (N : ℕ) → ℝ → (ZMod N → Bool) → ℝ
  | 0, _, _ => 0
  | n + 1, p, σ =>
    (∑ i : ZMod (n + 1), ∑ j : ZMod (n + 1),
      if i = j then 0
      else ∑' k : ℤ,
        (isingSpin (σ i) * isingSpin (σ j)) / |(i.val : ℝ) - j.val + k * (n + 1 : ℕ)| ^ p) +
    (2 / ((n + 1 : ℕ) : ℝ) ^ (p - 1)) * ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)

/-- Zero-length simplification for `energyAF`. -/
@[simp] theorem energyAF_zero (p : ℝ) (σ : ZMod 0 → Bool) : energyAF 0 p σ = 0 := by rfl

/-- Unfolding lemma for `energyAF` when `N ≠ 0`. -/
theorem energyAF_def (N : ℕ) [NeZero N] (p : ℝ) (σ : ZMod N → Bool) :
    energyAF N p σ =
      (∑ i : ZMod N, ∑ j : ZMod N,
        if i = j then 0
        else ∑' n : ℤ, (isingSpin (σ i) * isingSpin (σ j)) / |(i.val : ℝ) - j.val + n * N| ^ p) +
      (2 / (N : ℝ) ^ (p - 1)) * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- Total periodic Ising Hamiltonian combining ferromagnetic and antiferromagnetic terms. -/
noncomputable def energy (N : ℕ) (p J : ℝ) (σ : ZMod N → Bool) : ℝ :=
  energyFer N J σ + energyAF N p σ

/-- Zero-length simplification for `energy`. -/
@[simp] theorem energy_zero (p J : ℝ) (σ : ZMod 0 → Bool) : energy 0 p J σ = 0 := by
  simp [energy]

/-- Unfolding lemma for `energy`. -/
theorem energy_def (N : ℕ) (p J : ℝ) (σ : ZMod N → Bool) :
    energy N p J σ = energyFer N J σ + energyAF N p σ := by rfl

/-- Spin-flip invariance of the ferromagnetic energy. -/
theorem energyFer_not (N : ℕ) (J : ℝ) (σ : ZMod N → Bool) :
    energyFer N J (fun i ↦ !(σ i)) = energyFer N J σ := by
  cases N with
  | zero => rfl
  | succ n => simp [energyFer_def]

/-- Spin-flip invariance of the antiferromagnetic energy. -/
theorem energyAF_not (N : ℕ) (p : ℝ) (σ : ZMod N → Bool) :
    energyAF N p (fun i ↦ !(σ i)) = energyAF N p σ := by
  cases N with
  | zero => rfl
  | succ n => simp [energyAF_def]

/-- Global spin-flip invariance of the total periodic Hamiltonian. -/
theorem energy_not (N : ℕ) (p J : ℝ) (σ : ZMod N → Bool) :
    energy N p J (fun i ↦ !(σ i)) = energy N p J σ := by
  simp [energy_def, energyFer_not, energyAF_not]

/-- Spin-flip invariance under boolean `xor` with a fixed boolean `s`. -/
theorem energy_xor (N : ℕ) (p J : ℝ) (s : Bool) (σ : ZMod N → Bool) :
    energy N p J (fun i ↦ Bool.xor s (σ i)) = energy N p J σ := by
  cases s
  · simp
  · simpa [Bool.xor] using energy_not N p J σ

/-- Translation invariance of the ferromagnetic energy. -/
theorem energyFer_translate (N : ℕ) (J : ℝ) (σ : ZMod N → Bool) (τ : ZMod N) :
    energyFer N J (fun i ↦ σ (i + τ)) = energyFer N J σ := by
  cases N with
  | zero => rfl
  | succ n =>
    simp only [energyFer_def]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight τ) _ _ fun i ↦ ?_
    simp [add_right_comm]

private theorem zmod_val_add_sub_val_add {N : ℕ} [NeZero N] (i j τ : ZMod N) :
    ∃ k : ℤ, ((i.val : ℝ) - j.val) + k * N = ((i + τ).val : ℝ) - (j + τ).val := by
  have hi : ((i + τ).val : ℤ) ≡ (i.val : ℤ) + τ.val [ZMOD N] := by
    rw [ZMod.val_add]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have hj : ((j + τ).val : ℤ) ≡ (j.val : ℤ) + τ.val [ZMOD N] := by
    rw [ZMod.val_add]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have hmod : ((i + τ).val : ℤ) - (j + τ).val ≡ (i.val : ℤ) - j.val [ZMOD N] := by
    simpa using hi.sub hj
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  refine ⟨-k, ?_⟩
  have hreal : (i.val : ℝ) - j.val - (((i + τ).val : ℝ) - (j + τ).val) = (N : ℝ) * k := by
    exact_mod_cast hk
  rw [Int.cast_neg]
  linarith

/-- Translation invariance of the antiferromagnetic energy. -/
theorem energyAF_translate (N : ℕ) (p : ℝ) (σ : ZMod N → Bool) (τ : ZMod N) :
    energyAF N p (fun i ↦ σ (i + τ)) = energyAF N p σ := by
  cases N with
  | zero => rfl
  | succ m =>
    simp only [energyAF_def]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight τ) _ _ fun i ↦ ?_
    refine Fintype.sum_equiv (Equiv.addRight τ) _ _ fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : i + τ ≠ j + τ := fun h ↦ hij (add_right_cancel h)
      simp only [Equiv.coe_addRight, hij, hij', ↓reduceIte]
      obtain ⟨k, hk⟩ := zmod_val_add_sub_val_add i j τ
      refine (Equiv.addRight k).tsum_eq (fun n : ℤ ↦
        (isingSpin (σ (i + τ)) * isingSpin (σ (j + τ))) /
          |((i.val : ℝ) - j.val) + n * ((m + 1 : ℕ) : ℝ)| ^ p) |>.symm.trans ?_
      refine tsum_congr fun n ↦ ?_
      simp only [Equiv.coe_addRight, Int.cast_add]
      have harg : (i.val : ℝ) - j.val + (n + k) * ((m + 1 : ℕ) : ℝ) =
          ((i + τ).val : ℝ) - (j + τ).val + n * ((m + 1 : ℕ) : ℝ) := by
        linarith
      rw [harg]

/-- Translation invariance of the total periodic Hamiltonian. -/
theorem energy_translate (N : ℕ) (p J : ℝ) (σ : ZMod N → Bool) (τ : ZMod N) :
    energy N p J (fun i ↦ σ (i + τ)) = energy N p J σ := by
  simp [energy_def, energyFer_translate, energyAF_translate]

/-- Transporting a spin configuration across equal sizes via `ZMod.cast` preserves total energy. -/
theorem energy_cast_eq {m n : ℕ} (h : m = n) (p J : ℝ) (σ : ZMod n → Bool) :
    energy m p J (fun i ↦ σ (ZMod.cast i)) = energy n p J σ := by
  subst h
  simp

/-! ### Full-line integer sum and periodic extension -/

private noncomputable def zmodIntEquiv (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) - p.2 * N
  invFun j := ((j : ZMod N), -(j / (N : ℤ)))
  left_inv p := by
    obtain ⟨j₀, n⟩ := p
    have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    ext
    · simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_self, mul_zero, sub_zero]
    · simp only
      have hdiv : ((j₀.val : ℤ) - n * N) / (N : ℤ) = -n := by
        rw [sub_eq_add_neg, ← neg_mul, Int.add_mul_ediv_right _ _ hN,
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j₀.val_lt), zero_add]
      rw [hdiv, neg_neg]
  right_inv j := by
    dsimp only
    have hmod : ((j : ZMod N).val : ℤ) = j % (N : ℤ) := ZMod.val_intCast j
    rw [hmod, neg_mul, sub_neg_eq_add, mul_comm, Int.emod_add_mul_ediv]

private theorem zmodIntEquiv_apply {N : ℕ} [NeZero N] (j₀ : ZMod N) (n : ℤ) :
    zmodIntEquiv N (j₀, n) = (j₀.val : ℤ) - n * N := rfl

private theorem zmodIntEquiv_apply_cast {N : ℕ} [NeZero N] (j₀ : ZMod N) (n : ℤ) :
    ((zmodIntEquiv N (j₀, n) : ℤ) : ZMod N) = j₀ := by
  simp [zmodIntEquiv]

private theorem summable_int_rpow_inv {p : ℝ} (hp : 1 < p) (i : ℤ) :
    Summable (fun j : ℤ ↦ if j = i then (0 : ℝ) else 1 / |(i : ℝ) - j| ^ p) := by
  have hs : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ (-p)) := Real.summable_abs_int_rpow hp
  have hs' : Summable (fun j : ℤ ↦ |((j - i : ℤ) : ℝ)| ^ (-p)) := by
    rw [← (Equiv.addRight i).summable_iff]
    convert hs using 1
    ext k
    simp [Equiv.addRight]
  refine Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) (fun j ↦ ?_) hs'
  split_ifs with h
  · positivity
  · simp only [one_div, ← Real.rpow_neg (abs_nonneg _), Int.cast_sub, abs_sub_comm]
    exact le_rfl

private theorem tsum_int_ne_zero_inv_rpow {p : ℝ} (hp : 1 < p) :
    (∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / |(n : ℝ)| ^ p) =
      2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) := by
  have hs : Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else 1 / |(n : ℝ)| ^ p) := by
    simpa using summable_int_rpow_inv hp 0
  have hnat := hs.hasSum.nat_add_neg
  simp only [↓reduceIte, add_zero] at hnat
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hnat
  simp only [Nat.cast_zero, neg_zero, ↓reduceIte, add_zero, sub_zero] at hnat
  have hcongr : HasSum (fun n : ℕ ↦ 2 * (1 / ((n + 1 : ℝ) ^ p)))
      (∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / |(n : ℝ)| ^ p) := by
    refine hnat.congr_fun fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hif1 : (if ((n + 1 : ℕ) : ℤ) = 0 then (0 : ℝ)
        else 1 / |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ p) = 1 / ((n + 1 : ℝ) ^ p) := by
      split_ifs with h1
      · omega
      · push_cast
        rw [abs_of_pos hpos]
    have hif2 : (if -((n + 1 : ℕ) : ℤ) = 0 then (0 : ℝ)
        else 1 / |((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| ^ p) = 1 / ((n + 1 : ℝ) ^ p) := by
      split_ifs with h2
      · omega
      · push_cast
        rw [abs_neg, abs_of_pos hpos]
    rw [hif1, hif2]
    ring
  rw [hcongr.tsum_eq.symm, tsum_mul_left]

/-- Identification of `ZMod.finEquiv N` with natural-number casting. -/
theorem zmod_finEquiv_eq_natCast {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N i = (i.val : ZMod N) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply ZMod.val_injective
    exact (ZMod.val_natCast_of_lt i.isLt).symm

/-- Equivalence between the modular antiferromagnetic energy `energyAF N p σ` and the full-line
integer interaction sum over `i : Fin N` and `j : ℤ` (`j ≠ i`). -/
theorem energy_eq_full_int_sum {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p)
    (σ : ZMod N → Bool) :
    energyAF N p σ =
      ∑ i : Fin N, ∑' j : ℤ,
        if j = (i : ℤ) then 0
        else isingSpin (σ (i.val : ZMod N)) * isingSpin (σ (j : ZMod N)) /
          |(i.val : ℝ) - j| ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [energyAF_def]
  have hfin : (∑ i : Fin (m + 1), ∑' j : ℤ,
      if j = (i : ℤ) then 0
      else isingSpin (σ (i.val : ZMod (m + 1))) * isingSpin (σ (j : ZMod (m + 1))) /
        |(i.val : ℝ) - j| ^ p) =
      ∑ i : ZMod (m + 1), ∑' j : ℤ,
        if j = (i.val : ℤ) then 0
        else isingSpin (σ i) * isingSpin (σ (j : ZMod (m + 1))) / |(i.val : ℝ) - j| ^ p := by
    refine Fintype.sum_equiv (ZMod.finEquiv (m + 1)).toEquiv _ _ fun i ↦ ?_
    have hv : ((ZMod.finEquiv (m + 1)).toEquiv i).val = i.val := rfl
    have hc : (ZMod.finEquiv (m + 1)).toEquiv i = (i.val : ZMod (m + 1)) :=
      zmod_finEquiv_eq_natCast i
    simp_rw [hv, hc]
  rw [hfin]
  have heach : ∀ i : ZMod (m + 1),
      (∑' j : ℤ, if j = (i.val : ℤ) then 0
        else isingSpin (σ i) * isingSpin (σ (j : ZMod (m + 1))) / |(i.val : ℝ) - j| ^ p) =
      (∑ j : ZMod (m + 1),
        if i = j then 0
        else ∑' n : ℤ,
          (isingSpin (σ i) * isingSpin (σ j)) / |(i.val : ℝ) - j.val + n * (m + 1 : ℕ)| ^ p) +
      (2 / ((m + 1 : ℕ) : ℝ) ^ p) * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) := by
    intro i
    let f : ℤ → ℝ := fun j ↦
      if j = (i.val : ℤ) then 0
      else isingSpin (σ i) * isingSpin (σ (j : ZMod (m + 1))) / |(i.val : ℝ) - j| ^ p
    have hsf : Summable f := by
      refine Summable.of_norm_bounded (summable_int_rpow_inv hp (i.val : ℤ)) fun j ↦ ?_
      dsimp only [f]
      split_ifs with h
      · simp
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_isingSpin, abs_isingSpin, mul_one,
          abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (by
            intro h0
            apply h
            have h0' : (i.val : ℝ) = (j : ℝ) := sub_eq_zero.mp h0
            exact_mod_cast h0'.symm)) p)]
        exact le_rfl
    have hprod : (∑' j : ℤ, f j) =
        ∑ j₀ : ZMod (m + 1), ∑' n : ℤ, f (zmodIntEquiv (m + 1) (j₀, n)) := by
      rw [← (zmodIntEquiv (m + 1)).tsum_eq f]
      have hs' : Summable (fun q : ZMod (m + 1) × ℤ ↦ f (zmodIntEquiv (m + 1) q)) :=
        (zmodIntEquiv (m + 1)).summable_iff.mpr hsf
      rw [hs'.tsum_prod, tsum_fintype]
    rw [hprod]
    have hsplit : (∑ j₀ : ZMod (m + 1), ∑' n : ℤ, f (zmodIntEquiv (m + 1) (j₀, n))) =
        (∑ j₀ : ZMod (m + 1),
          if i = j₀ then 0 else ∑' n : ℤ, f (zmodIntEquiv (m + 1) (j₀, n))) +
        ∑' n : ℤ, f (zmodIntEquiv (m + 1) (i, n)) := by
      let g : ZMod (m + 1) → ℝ := fun j₀ ↦ ∑' n : ℤ, f (zmodIntEquiv (m + 1) (j₀, n))
      calc (∑ j₀ : ZMod (m + 1), g j₀)
          = ∑ j₀ : ZMod (m + 1),
              ((if i = j₀ then 0 else g j₀) + (if i = j₀ then g j₀ else 0)) := by
            refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
            split_ifs <;> ring
        _ = (∑ j₀ : ZMod (m + 1), if i = j₀ then 0 else g j₀) +
            ∑ j₀ : ZMod (m + 1), (if i = j₀ then g j₀ else 0) := Finset.sum_add_distrib
        _ = (∑ j₀ : ZMod (m + 1), if i = j₀ then 0 else g j₀) + g i := by
            congr 1
            rw [Finset.sum_ite_eq Finset.univ i g]
            simp
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      by_cases hij : i = j₀
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        refine tsum_congr fun n ↦ ?_
        have hne : zmodIntEquiv (m + 1) (j₀, n) ≠ (i.val : ℤ) := by
          intro heq
          apply hij
          have := congrArg (fun k : ℤ ↦ (k : ZMod (m + 1))) heq
          rw [zmodIntEquiv_apply_cast] at this
          simpa using this.symm
        dsimp only [f]
        split_ifs with heq
        · exact (hne heq).elim
        · rw [zmodIntEquiv_apply_cast, zmodIntEquiv_apply]
          congr 1; congr 1; congr 1
          push_cast; ring
    · have hii : (∑' n : ℤ, f (zmodIntEquiv (m + 1) (i, n))) =
          ∑' n : ℤ, if n = 0 then (0 : ℝ) else
            (1 / ((m + 1 : ℕ) : ℝ) ^ p) * (1 / |(n : ℝ)| ^ p) := by
        refine tsum_congr fun n ↦ ?_
        have hcond : zmodIntEquiv (m + 1) (i, n) = (i.val : ℤ) ↔ n = 0 := by
          simp only [zmodIntEquiv, Equiv.coe_fn_mk, sub_eq_self, mul_eq_zero]
          omega
        dsimp only [f]
        by_cases hn : n = 0
        · subst hn
          have heq : zmodIntEquiv (m + 1) (i, 0) = (i.val : ℤ) := hcond.mpr rfl
          simp [heq]
        · have hne' : zmodIntEquiv (m + 1) (i, n) ≠ (i.val : ℤ) := mt hcond.mp hn
          split_ifs with heq
          · exact (hne' heq).elim
          · rw [zmodIntEquiv_apply_cast, isingSpin_mul_self, zmodIntEquiv_apply]
            have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN
            have harg : (i.val : ℝ) - ((i.val : ℤ) - n * ((m + 1 : ℕ) : ℤ) : ℤ) =
                (n : ℝ) * ((m + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [harg, abs_mul, abs_of_pos hNpos, Real.mul_rpow (abs_nonneg _) hNpos.le]
            field_simp
      rw [hii]
      have hpull : (∑' n : ℤ, if n = 0 then (0 : ℝ) else
            (1 / ((m + 1 : ℕ) : ℝ) ^ p) * (1 / |(n : ℝ)| ^ p)) =
          (1 / ((m + 1 : ℕ) : ℝ) ^ p) * ∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / |(n : ℝ)| ^ p := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ by split_ifs <;> ring
      rw [hpull, tsum_int_ne_zero_inv_rpow hp]
      ring
  simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  congr 1
  have hNp : ((m + 1 : ℕ) : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) ^ p) =
      2 / ((m + 1 : ℕ) : ℝ) ^ (p - 1) := by
    have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN
    rw [Real.rpow_sub hNpos, Real.rpow_one]
    field_simp
  rw [← mul_assoc, hNp]

/-! ### Periodic extension and energy scaling -/

/-- Periodic extension of a spin state on `ZMod N` to `ZMod (M * N)`. -/
def periodicExtend (N M : ℕ) (σ : ZMod N → Bool) : ZMod (M * N) → Bool :=
  fun i ↦ σ (ZMod.cast i)

/-- Unfolding lemma for `periodicExtend`. -/
theorem periodicExtend_def (N M : ℕ) (σ : ZMod N → Bool) (i : ZMod (M * N)) :
    periodicExtend N M σ i = σ (ZMod.cast i) := by rfl

private theorem zmod_cast_add_one {N M : ℕ} (i : ZMod (M * N)) :
    (ZMod.cast (i + 1) : ZMod N) = ZMod.cast i + 1 := by
  have hdvd : N ∣ M * N := dvd_mul_left N M
  rw [ZMod.cast_add hdvd, ZMod.cast_one hdvd]

private theorem zmod_cast_intCast {N M : ℕ} (j : ℤ) :
    (ZMod.cast (j : ZMod (M * N)) : ZMod N) = (j : ZMod N) :=
  ZMod.cast_intCast (dvd_mul_left N M) j

private noncomputable def finMulEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) where
  toFun p := ⟨p.1.val * N + p.2.val, by
    have h1 : p.1.val + 1 ≤ M := p.1.isLt
    have h2 : p.2.val < N := p.2.isLt
    nlinarith⟩
  invFun i :=
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at i; exact i.elim0
    ⟨⟨i.val / N, Nat.div_lt_of_lt_mul (by
      have hi : i.val < M * N := i.isLt
      nlinarith)⟩,
     ⟨i.val % N, Nat.mod_lt _ hN⟩⟩
  left_inv p := by
    obtain ⟨q, r⟩ := p
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
      exfalso; have hlt := r.isLt; subst h0; exact Nat.not_lt_zero _ hlt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only
      rw [Nat.mul_comm q.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt r.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_comm q.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  right_inv i := by
    ext
    simp [Nat.mul_comm (i.val / N) N, Nat.div_add_mod]

/-- Periodicity scaling of the ferromagnetic energy under `periodicExtend`. -/
theorem energyFer_mul {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (J : ℝ) (σ : ZMod N → Bool) :
    energyFer (M * N) J (periodicExtend N M σ) = M * energyFer N J σ := by
  have hMN : 0 < M * N := Nat.mul_pos hM hN
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (M * N) := ⟨hMN.ne'⟩
  rw [energyFer_def, energyFer_def]
  have hsum1 : (∑ i : ZMod (M * N),
      isingSpin (periodicExtend N M σ i) * isingSpin (periodicExtend N M σ (i + 1))) =
      ∑ i : Fin (M * N),
        isingSpin (σ (i.val : ZMod N)) * isingSpin (σ ((i.val : ZMod N) + 1)) := by
    refine Fintype.sum_equiv (ZMod.finEquiv (M * N)).symm.toEquiv _ _ fun i ↦ ?_
    simp only [RingEquiv.toEquiv_eq_coe]
    have hi : ZMod.finEquiv (M * N) ((ZMod.finEquiv (M * N)).symm i) = i :=
      (ZMod.finEquiv (M * N)).apply_symm_apply i
    have hcast_eq : (ZMod.cast i : ZMod N) =
        (((ZMod.finEquiv (M * N)).symm i).val : ZMod N) := by
      conv_lhs => rw [← hi, zmod_finEquiv_eq_natCast, ZMod.cast_natCast (dvd_mul_left N M)]
    simp only [periodicExtend_def, zmod_cast_add_one, hcast_eq]
    rfl
  have hsum2 : (∑ i : Fin (M * N),
      isingSpin (σ (i.val : ZMod N)) * isingSpin (σ ((i.val : ZMod N) + 1))) =
      M * ∑ r : Fin N, isingSpin (σ (r.val : ZMod N)) * isingSpin (σ ((r.val : ZMod N) + 1)) := by
    refine (Fintype.sum_equiv (finMulEquiv M N)
      (fun p : Fin M × Fin N ↦
        isingSpin (σ (p.2.val : ZMod N)) * isingSpin (σ ((p.2.val : ZMod N) + 1)))
      (fun i : Fin (M * N) ↦
        isingSpin (σ (i.val : ZMod N)) * isingSpin (σ ((i.val : ZMod N) + 1)))
      fun ⟨q, r⟩ ↦ ?_).symm.trans ?_
    · simp [finMulEquiv]
    · simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  have hsum3 : (∑ r : Fin N,
      isingSpin (σ (r.val : ZMod N)) * isingSpin (σ ((r.val : ZMod N) + 1))) =
      ∑ i : ZMod N, isingSpin (σ i) * isingSpin (σ (i + 1)) := by
    refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun i ↦ ?_
    simp [zmod_finEquiv_eq_natCast]
  rw [hsum1, hsum2, hsum3]
  ring

/-- Periodicity scaling of the antiferromagnetic energy under `periodicExtend`. -/
theorem energyAF_mul {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {p : ℝ} (hp : 1 < p)
    (σ : ZMod N → Bool) :
    energyAF (M * N) p (periodicExtend N M σ) = M * energyAF N p σ := by
  have hMN : 0 < M * N := Nat.mul_pos hM hN
  rw [energy_eq_full_int_sum hMN hp, energy_eq_full_int_sum hN hp]
  refine (Fintype.sum_equiv (finMulEquiv M N)
    (fun q : Fin M × Fin N ↦ ∑' j : ℤ,
      if j = (q.2 : ℤ) then 0
      else isingSpin (σ (q.2.val : ZMod N)) * isingSpin (σ (j : ZMod N)) /
        |(q.2.val : ℝ) - j| ^ p)
    (fun i : Fin (M * N) ↦ ∑' j : ℤ,
      if j = (i : ℤ) then 0
      else isingSpin (periodicExtend N M σ (i.val : ZMod (M * N))) *
        isingSpin (periodicExtend N M σ (j : ZMod (M * N))) / |(i.val : ℝ) - j| ^ p)
    fun ⟨q, r⟩ ↦ ?_).symm.trans ?_
  · simp only [finMulEquiv, Equiv.coe_fn_mk, periodicExtend_def,
      ZMod.cast_natCast (dvd_mul_left N M), zmod_cast_intCast]
    have hqN : ((q.val * N + r.val : ℕ) : ZMod N) = (r.val : ZMod N) := by simp
    rw [hqN]
    refine (Equiv.subRight ((q.val * N : ℕ) : ℤ)).tsum_eq _ |>.symm.trans ?_
    refine tsum_congr fun j' ↦ ?_
    simp only [Equiv.subRight_apply]
    have hcond : j' - ((q.val * N : ℕ) : ℤ) = (r.val : ℤ) ↔
        j' = ((q.val * N + r.val : ℕ) : ℤ) := by
      push_cast; omega
    have hcast : ((j' - ((q.val * N : ℕ) : ℤ) : ℤ) : ZMod N) = (j' : ZMod N) := by simp
    by_cases h : j' = ((q.val * N + r.val : ℕ) : ℤ)
    · subst h
      simp
    · have h' : j' - ((q.val * N : ℕ) : ℤ) ≠ (r.val : ℤ) := mt hcond.mp h
      simp only [h, h', ↓reduceIte, hcast]
      congr 1; congr 1; congr 1
      push_cast; ring
  · simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]

/-- Periodicity identity: extending an `N`-periodic spin state to `M * N` sites scales the
total energy by `M`. -/
theorem energy_mul {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {p : ℝ} (hp : 1 < p) (J : ℝ)
    (σ : ZMod N → Bool) :
    energy (M * N) p J (periodicExtend N M σ) = M * energy N p J σ := by
  simp only [energy_def, energyFer_mul hN hM J σ, energyAF_mul hN hM hp σ]
  ring

end Papers.arxiv_2503_16230

end
