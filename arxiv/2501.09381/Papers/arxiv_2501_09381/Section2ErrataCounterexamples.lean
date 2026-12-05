module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_09381.HolderRBFBound

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiling Counterexamples for Section 2 Statement Discrepancies

This module formalizes compiling counterexamples on genuine carriers for the two Section 2
statement discrepancies in José M. Ramón, Juan Ruiz-Álvarez, and Dionisio F. Yáñez,
"Non-linear Partition of Unity method" (`arXiv:2501.09381v1`,
`yanezetal.tex`):

1. **Unsubtracted origin decay in $\mathcal{C}^{2k}_\nu(\mathbb{R}^n)$ (Section 2, line 212)**:
   `Papers.«arxiv-2501.09381».not_isStrictlyPosDefKernel_of_iteratedFDeriv_isBigO_zero` proves that
   requiring $\|D^{2k}\Phi(\mathbf{z})\| = O(\|\mathbf{z}\|_2^\nu)$ ($\nu > 0$) without
   subtracting $D^{2k}\Phi(\mathbf{0})$ forces $D^{2k}\Phi(\mathbf{0}) = 0$, which contradicts
   strict positive definiteness of $(\mathbf{x}, \mathbf{y}) \mapsto \Phi(\mathbf{x} - \mathbf{y})$
   on $\mathbb{R}^n$ for every $n \ge 1$ and $k \ge 0$.
2. **Kernel-independent constant $C$ in Theorem 2.1 (`\label{thrbf}`, lines 222–226)**:
   `Papers.«arxiv-2501.09381».not_exists_kernelIndependent_rbfInterp_bound` proves on the open
   unit square $\Omega = (0, 1)^2$ (verified bounded with interior cone condition in
   `isBounded_Ioo_pi` and `exists_hasInteriorConeCondition_Ioo_pi`) that scaling a strictly
   positive definite kernel $\Phi \mapsto \alpha \Phi$ ($\alpha > 0$) refutes any error constant
   $C > 0$ independent of $\Phi$.

## Source correspondence

* `yanezetal.tex` (`arXiv:2501.09381v1`), Section 2
  (`\label{rbfinterpolation}`), lines 209–226:
  - Line 212: `not_isStrictlyPosDefKernel_of_iteratedFDeriv_isBigO_zero`.
  - Lines 222–226 (`\label{thrbf}`): `isBounded_Ioo_pi`,
    `exists_hasInteriorConeCondition_Ioo_pi`, `not_exists_kernelIndependent_rbfInterp_bound`.
-/

@[expose] public section

open Set Function Filter
open scoped InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2501_09381

private lemma alternating_choose_pow_le {q : ℕ} :
    ∀ {r m : ℕ}, r ≤ q → r < m →
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ r = 0 := by
  induction q with
  | zero =>
    intro r m hr0 hrm
    have hr : r = 0 := Nat.le_zero.mp hr0
    subst hr
    have hm_ne : m ≠ 0 := by omega
    have h0 : ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (m.choose j : ℤ) = 0 :=
      Int.alternating_sum_range_choose_of_ne hm_ne
    have hR : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) = 0 := by
      exact_mod_cast h0
    have hmul := congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ m * x) hR
    rw [mul_zero, Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hmul
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ j := by
      have h1 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - j + j) := by rw [Nat.sub_add_cancel hj_le]
      have h2 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [h1, pow_add, mul_assoc, ← pow_two, h2, mul_one]
    rw [pow_zero, mul_one, hsign, mul_assoc]
  | succ q ih =>
    intro r m hrq hrm
    rcases eq_or_lt_of_le hrq with rfl | hlt
    · rcases m with _ | m'
      · omega
      have hterm : ∀ j ∈ Finset.range (m' + 2),
          (-1 : ℝ) ^ (m' + 1 - j) * ((m' + 1).choose j : ℝ) * (j : ℝ) ^ (q + 1) =
            if j = 0 then 0
            else ((m' + 1 : ℕ) : ℝ) *
              ((-1 : ℝ) ^ (m' - (j - 1)) * (m'.choose (j - 1) : ℝ) *
                (((j - 1 : ℕ) : ℝ) + 1) ^ q) := fun j _ ↦ by
        rcases j with _ | j'
        · simp
        · have hsub : m' + 1 - (j' + 1) = m' - j' := Nat.succ_sub_succ m' j'
          have hch : (m' + 1) * m'.choose j' = (m' + 1).choose (j' + 1) * (j' + 1) :=
            Nat.add_one_mul_choose_eq m' j'
          have hchR : ((m' + 1).choose (j' + 1) : ℝ) * ((j' + 1 : ℕ) : ℝ) =
              ((m' + 1 : ℕ) : ℝ) * (m'.choose j' : ℝ) := by exact_mod_cast hch.symm
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub]
          calc (-1 : ℝ) ^ (m' - j') * ((m' + 1).choose (j' + 1) : ℝ) *
                  ((j' + 1 : ℕ) : ℝ) ^ (q + 1)
              = (-1 : ℝ) ^ (m' - j') * (((m' + 1).choose (j' + 1) : ℝ) * ((j' + 1 : ℕ) : ℝ)) *
                  ((j' : ℝ) + 1) ^ q := by rw [pow_succ']; push_cast; ring
            _ = ((m' + 1 : ℕ) : ℝ) *
                  ((-1 : ℝ) ^ (m' - j') * (m'.choose j' : ℝ) * ((j' : ℝ) + 1) ^ q) := by
                rw [hchR]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, ← Finset.mul_sum]
      suffices hsum0 : (∑ x ∈ Finset.range (m' + 1),
          (-1 : ℝ) ^ (m' - x) * (m'.choose x : ℝ) * ((x : ℝ) + 1) ^ q) = 0 by
        rw [hsum0, mul_zero]
      have hexp : ∀ x : ℕ, ((x : ℝ) + 1) ^ q =
          ∑ s ∈ Finset.range (q + 1), (q.choose s : ℝ) * (x : ℝ) ^ s := fun x ↦ by
        simpa [one_pow, mul_one, mul_comm] using add_pow (x : ℝ) 1 q
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_le : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hs_lt_m : s < m' := by omega
      have hpull : (∑ x ∈ Finset.range (m' + 1),
          (-1 : ℝ) ^ (m' - x) * (m'.choose x : ℝ) * ((q.choose s : ℝ) * (x : ℝ) ^ s)) =
          (q.choose s : ℝ) * ∑ x ∈ Finset.range (m' + 1),
            (-1 : ℝ) ^ (m' - x) * (m'.choose x : ℝ) * (x : ℝ) ^ s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, ih hs_le hs_lt_m, mul_zero]
    · exact ih (Nat.le_of_lt_succ hlt) hrm

private lemma alternating_choose_pow_eq_zero {m r : ℕ} (hr : r < m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ r = 0 :=
  alternating_choose_pow_le le_rfl hr

private lemma double_alternating_sub_pow_eq_zero {m r : ℕ} (hr : r < 2 * m) (h : ℝ) :
    ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
        ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * (((j : ℝ) - (l : ℝ)) * h) ^ r = 0 := by
  have hterm : ∀ j l : ℕ, (((j : ℝ) - (l : ℝ)) * h) ^ r =
      h ^ r * ∑ s ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r - s) * (r.choose s : ℝ) * (j : ℝ) ^ s * (l : ℝ) ^ (r - s) := fun j l ↦ by
    rw [mul_pow, mul_comm (h ^ r), sub_eq_add_neg, add_pow]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]; ring
  simp_rw [hterm]
  have hswap : (∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) *
        (h ^ r * ∑ s ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ (r - s) * (r.choose s : ℝ) * (j : ℝ) ^ s * (l : ℝ) ^ (r - s))) =
      ∑ s ∈ Finset.range (r + 1), (h ^ r * (-1 : ℝ) ^ (r - s) * (r.choose s : ℝ)) *
        ((∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ s) *
        (∑ l ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * (l : ℝ) ^ (r - s))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ x ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * ((-1 : ℝ) ^ (m - x) * (m.choose x : ℝ)) *
          (h ^ r * ((-1 : ℝ) ^ (r - s) * (r.choose s : ℝ) * (j : ℝ) ^ s * (x : ℝ) ^ (r - s)))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  by_cases hsm : s < m
  · rw [alternating_choose_pow_eq_zero hsm, zero_mul, mul_zero]
  · have hrs : r - s < m := by omega
    rw [alternating_choose_pow_eq_zero hrs, mul_zero, mul_zero]

private lemma finiteDiff_double_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : ℕ) (f : ℕ → E) :
    (∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) • f (2 * k)) =
      ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) •
        ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) • f (r + j) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hpascal_diff : ∀ g : ℕ → E,
        (∑ k ∈ Finset.range (m + 2),
          ((-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ)) • g k) =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) • (g (k + 1) - g k) := fun g ↦ by
      have hs1 : (∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) • g (k + 1)) =
          ∑ k ∈ Finset.range (m + 2),
            ((-1 : ℝ) ^ (m + 1 - k) * (if k = 0 then (0 : ℝ) else (m.choose (k - 1) : ℝ))) •
              g k := by
        conv_rhs => rw [Finset.sum_range_succ']
        have hzero : ((-1 : ℝ) ^ (m + 1 - 0) *
            if (0 : ℕ) = 0 then (0 : ℝ) else (m.choose (0 - 1) : ℝ)) • g 0 = 0 := by simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk0 : (if k + 1 = 0 then (0 : ℝ) else (m.choose (k + 1 - 1) : ℝ)) =
            (m.choose k : ℝ) := by simp
        rw [hk0, Nat.succ_sub_succ]
      have hs2 : (∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) • g k) =
          ∑ k ∈ Finset.range (m + 2),
            ((-1 : ℝ) ^ (m + 1 - k) * (-(m.choose k : ℝ))) • g k := by
        conv_rhs => rw [Finset.sum_range_succ]
        rw [Nat.choose_succ_self, Nat.cast_zero, neg_zero, mul_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.succ_sub hk_le, pow_succ]; congr 1; ring
      simp_rw [smul_sub, Finset.sum_sub_distrib, hs1, hs2, ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases k with _ | k'
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ,
          Nat.cast_add]; congr 1; ring
    have hpascal_add : ∀ W : ℕ → E,
        (∑ r ∈ Finset.range (m + 2), ((m + 1).choose r : ℝ) • W r) =
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) • (W (r + 1) + W r) := fun W ↦ by
      have hs1 : (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) • W (r + 1)) =
          ∑ r ∈ Finset.range (m + 2),
            (if r = 0 then (0 : ℝ) else (m.choose (r - 1) : ℝ)) • W r := by
        conv_rhs => rw [Finset.sum_range_succ']
        have hzero : (if (0 : ℕ) = 0 then (0 : ℝ) else (m.choose (0 - 1) : ℝ)) • W 0 = 0 := by simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr0 : (if r + 1 = 0 then (0 : ℝ) else (m.choose (r + 1 - 1) : ℝ)) =
            (m.choose r : ℝ) := by simp
        rw [hr0]
      have hs2 : (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) • W r) =
          ∑ r ∈ Finset.range (m + 2), (m.choose r : ℝ) • W r := by
        conv_rhs => rw [Finset.sum_range_succ]
        rw [Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero]
      simp_rw [smul_add, Finset.sum_add_distrib, hs1, hs2, ← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases r with _ | r'
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ,
          Nat.cast_add]
    rw [hpascal_diff (fun k ↦ f (2 * k)), hpascal_add]
    have hlhs : (∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) • (f (2 * (k + 1)) - f (2 * k))) =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) • (f (2 * k + 2) - f (2 * k)) := rfl
    rw [hlhs, ih (fun i ↦ f (i + 2) - f i)]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    rw [hpascal_diff (fun j ↦ f (r + 1 + j)), hpascal_diff (fun j ↦ f (r + j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add]
    have hidx1 : r + 1 + (j + 1) = r + j + 2 := by omega
    have hidx2 : r + 1 + j = r + (j + 1) := by omega
    rw [hidx1, hidx2]; congr 1; abel

private lemma tendsto_finset_sum_zero {α : Type*} {l : Filter α} {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Counterexample to Unsubtracted Origin Decay in $\mathcal{C}^{2k}_\nu(\mathbb{R}^n)$**: for
any `n ≥ 1`, `k : ℕ`, `0 < ν`, and `Φ : EuclideanSpace ℝ (Fin n) → ℝ` with
`ContDiff ℝ (2 * k : ℕ) Φ`, if `‖iteratedFDeriv ℝ (2 * k) Φ z‖ ≤ C * ‖z‖ ^ ν` near `0`, then
`(x, y) ↦ Φ (x - y)` is NOT strictly positive definite on `EuclideanSpace ℝ (Fin n)`. -/
theorem not_isStrictlyPosDefKernel_of_iteratedFDeriv_isBigO_zero {n : ℕ} [NeZero n] (k : ℕ)
    {ν : ℝ} (hν : 0 < ν) {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ (2 * k : ℕ) Φ)
    (hbigO : ∃ C ≥ 0, ∃ ρ > 0, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ ρ →
      ‖iteratedFDeriv ℝ (2 * k) Φ z‖ ≤ C * ‖z‖ ^ ν) :
    ¬ Matrix.IsStrictlyPosDefKernel (fun x y ↦ Φ (x - y)) := by
  intro hspd
  obtain ⟨_, _, ρ, hρ_pos, hbound⟩ := hbigO
  have hjet_eq_zero : iteratedFDeriv ℝ (2 * k) Φ 0 = 0 := by
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    simpa [Real.zero_rpow hν.ne'] using hbound 0 (by simpa using hρ_pos.le)
  let i0 : Fin n := 0
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hc : e₀ i0 = 0 := by rw [h0]; simp
    simp [e₀] at hc
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hL_apply : ∀ t : ℝ, L t = t • e₀ := fun t ↦ by simp [L]
  let φ : ℝ → ℝ := Φ ∘ L
  have hφ_cd : ContDiff ℝ (2 * k : ℕ) φ := hcd.comp L.contDiff
  have hφ_deriv_zero : iteratedDeriv (2 * k) φ 0 = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_right hcd (0 : ℝ) (i := 2 * k) le_rfl]
    simp [hL_apply, hjet_eq_zero]
  have hK1_spd : Matrix.IsStrictlyPosDefKernel (fun s t : ℝ ↦ φ (s - t)) := by
    have hcomp := hspd.comp_injective (f := L) fun s t hst ↦ by
      have hsub : (s - t) • e₀ = 0 := by simpa [hL_apply, sub_smul] using sub_eq_zero.mpr hst
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he₀_ne)
    simpa [φ, hL_apply, sub_smul] using hcomp
  let hk1 : Matrix.PosSemidef (fun s t : ℝ ↦ φ (s - t)) := hK1_spd.posSemidef
  rcases k with _ | k'
  · have hφ0 : φ 0 = 0 := by simpa using hφ_deriv_zero
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let c : Fin 1 → ℝ := fun _ ↦ 1
    have hc_ne : c ≠ 0 := fun hc0 ↦ (one_ne_zero (α := ℝ)) (congrFun hc0 0)
    have hpos := (Matrix.isStrictlyPosDefKernel_iff.mp hK1_spd).2 0 x
      (Function.injective_of_subsingleton x) c hc_ne
    simp [x, c, hφ0] at hpos
  · set m : ℕ := k' + 1
    let wVec : ℝ → ℝ → hk1.KolmogorovSpace := fun s h ↦
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) • hk1.kolmogorovFeature (s + (j : ℝ) * h)
    have hw_norm_sq : ∀ s h : ℝ, ‖wVec s h‖ ^ 2 =
        ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
            ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * φ (((j : ℝ) - (l : ℝ)) * h) :=
      fun s h ↦ by
        dsimp only [wVec]
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right, hk1.inner_kolmogorovFeature]
        have hsub : (s + (j : ℝ) * h) - (s + (l : ℝ) * h) = ((j : ℝ) - (l : ℝ)) * h := by ring
        rw [hsub]; ring
    have hw_shift_norm : ∀ s h : ℝ, ‖wVec s h‖ = ‖wVec 0 h‖ := fun s h ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hw_norm_sq s h).trans (hw_norm_sq 0 h).symm)
    have hv1_pos : 0 < ‖wVec 0 1‖ := by
      let x : Fin (m + 1) → ℝ := fun j ↦ (j : ℝ)
      have hx_inj : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
      let c : Fin (m + 1) → ℝ := fun j ↦ (-1 : ℝ) ^ (m - j.1) * (m.choose j.1 : ℝ)
      have hc_ne : c ≠ 0 := fun hc0 ↦ by
        have h0 := congrFun hc0 ⟨m, Nat.lt_succ_self m⟩; simp [c] at h0
      have hpos := (Matrix.isStrictlyPosDefKernel_iff.mp hK1_spd).2 m x hx_inj c hc_ne
      have hsq : ‖wVec 0 1‖ ^ 2 =
          ∑ j : Fin (m + 1), ∑ l : Fin (m + 1), c j * c l * φ (x j - x l) := by
        rw [hw_norm_sq 0 1, ← Fin.sum_univ_eq_sum_range _ (m + 1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Fin.sum_univ_eq_sum_range _ (m + 1)]
        exact Finset.sum_congr rfl fun l _ ↦ by dsimp [c, x]; rw [mul_one]
      exact norm_pos_iff.mpr fun hv0 ↦ by rw [hv0, norm_zero, zero_pow two_ne_zero] at hsq; linarith
    have hv_double : ∀ h : ℝ, ‖wVec 0 (2 * h)‖ ≤ (2 : ℝ) ^ m * ‖wVec 0 h‖ := fun h ↦ by
      have hid := finiteDiff_double_eq_sum m (fun i ↦ hk1.kolmogorovFeature ((i : ℝ) * h))
      have hlhs : (∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) •
            hk1.kolmogorovFeature (((2 * k : ℕ) : ℝ) * h)) = wVec 0 (2 * h) := by
        dsimp only [wVec]
        exact Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring
      have hrhs : (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) •
          ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) •
            hk1.kolmogorovFeature (((r + j : ℕ) : ℝ) * h)) =
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) • wVec ((r : ℝ) * h) h :=
        Finset.sum_congr rfl fun r _ ↦ congrArg _ <| Finset.sum_congr rfl fun j _ ↦ by
          congr 2; push_cast; ring
      rw [hlhs, hrhs] at hid
      rw [hid]
      calc ‖∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) • wVec ((r : ℝ) * h) h‖
          ≤ ∑ r ∈ Finset.range (m + 1), ‖(m.choose r : ℝ) • wVec ((r : ℝ) * h) h‖ :=
            norm_sum_le _ _
        _ = ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * ‖wVec 0 h‖ :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), hw_shift_norm]
        _ = (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ)) * ‖wVec 0 h‖ := (Finset.sum_mul ..).symm
        _ = (2 : ℝ) ^ m * ‖wVec 0 h‖ := by
            congr 1; exact_mod_cast Nat.sum_range_choose m
    have hv_dyadic : ∀ p : ℕ, ‖wVec 0 1‖ ≤ ((2 : ℝ) ^ p) ^ m * ‖wVec 0 (((2 : ℝ) ^ p)⁻¹)‖ := by
      intro p; induction p with
      | zero => simp
      | succ p ih =>
        have hstep := hv_double (((2 : ℝ) ^ (p + 1))⁻¹)
        have harg : 2 * ((2 : ℝ) ^ (p + 1))⁻¹ = ((2 : ℝ) ^ p)⁻¹ := by
          rw [pow_succ']; field_simp
        rw [harg] at hstep
        have hexp : ((2 : ℝ) ^ p) ^ m * (2 : ℝ) ^ m = ((2 : ℝ) ^ (p + 1)) ^ m := by
          rw [← pow_mul, ← pow_add, pow_succ, ← pow_mul]; ring
        calc ‖wVec 0 1‖
            ≤ ((2 : ℝ) ^ p) ^ m * ‖wVec 0 (((2 : ℝ) ^ p)⁻¹)‖ := ih
          _ ≤ ((2 : ℝ) ^ p) ^ m * ((2 : ℝ) ^ m * ‖wVec 0 (((2 : ℝ) ^ (p + 1))⁻¹)‖) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (((2 : ℝ) ^ p) ^ m * (2 : ℝ) ^ m) * ‖wVec 0 (((2 : ℝ) ^ (p + 1))⁻¹)‖ := by ring
          _ = ((2 : ℝ) ^ (p + 1)) ^ m * ‖wVec 0 (((2 : ℝ) ^ (p + 1))⁻¹)‖ := by rw [hexp]
    let P : ℝ → ℝ := taylorWithinEval φ (2 * m) Set.univ 0
    let Rem : ℝ → ℝ := fun x ↦ φ x - P x
    have hP_eval : ∀ x : ℝ, P x =
        ∑ r ∈ Finset.range (2 * m), ((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ 0) * x ^ r :=
      fun x ↦ by
        have h := taylor_within_apply φ (2 * m) Set.univ 0 x
        simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul] at h
        rw [Finset.sum_range_succ, show 2 * m = 2 * (k' + 1) from rfl, hφ_deriv_zero, mul_zero,
          add_zero] at h
        exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hP_double0 : ∀ h : ℝ, ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
          ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * P (((j : ℝ) - (l : ℝ)) * h) = 0 := fun h ↦ by
      simp_rw [hP_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ r ∈ Finset.range (2 * m), ((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ 0) *
          ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
              ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * (((j : ℝ) - (l : ℝ)) * h) ^ r
      · trans ∑ l ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) *
              (((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ 0) * (((j : ℝ) - (l : ℝ)) * h) ^ r)
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
      · refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [double_alternating_sub_pow_eq_zero (Finset.mem_range.mp hr) h, mul_zero]
    have hRem_lim : Tendsto (fun x : ℝ ↦ Rem x / x ^ (2 * m)) (𝓝 0) (𝓝 0) := by
      simpa [Rem, P, nhdsWithin_univ] using
        Real.taylor_tendsto convex_univ (Set.mem_univ (0 : ℝ)) hφ_cd.contDiffOn
    have hpair_lim : ∀ j l : ℕ, Tendsto
        (fun h : ℝ ↦ h⁻¹ ^ (2 * m) *
          (((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
            ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * Rem (((j : ℝ) - (l : ℝ)) * h)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun j l ↦ by
      by_cases hjl : j = l
      · subst hjl
        have hR0 : Rem 0 = 0 := by simp [Rem, P]
        simp [hR0]
      · have hdiff_ne : (j : ℝ) - (l : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (Nat.cast_injective.ne hjl)
        have hlin : Tendsto (fun h : ℝ ↦ ((j : ℝ) - (l : ℝ)) * h) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun h : ℝ ↦ ((j : ℝ) - (l : ℝ)) * h) := by fun_prop
          simpa using hc.tendsto 0
        have hcomp : Tendsto
            (fun h : ℝ ↦ Rem (((j : ℝ) - (l : ℝ)) * h) / (((j : ℝ) - (l : ℝ)) * h) ^ (2 * m))
            (𝓝[>] 0) (𝓝 0) :=
          (hRem_lim.comp hlin).mono_left nhdsWithin_le_nhds
        have hmul := hcomp.const_mul
          (((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
            ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * ((j : ℝ) - (l : ℝ)) ^ (2 * m))
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh0 : h ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) (Set.mem_Ioi.mp hh).ne'
        have hd0 : ((j : ℝ) - (l : ℝ)) ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hdiff_ne
        rw [mul_pow, inv_pow]; field_simp [hh0, hd0]
    have hnorm_lim : Tendsto (fun h : ℝ ↦ h⁻¹ ^ (2 * m) * ‖wVec 0 h‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsum : Tendsto
          (fun h : ℝ ↦ ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
            h⁻¹ ^ (2 * m) * (((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
              ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * Rem (((j : ℝ) - (l : ℝ)) * h)))
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_finset_sum_zero (Finset.range (m + 1)) fun j _ ↦
          tendsto_finset_sum_zero (Finset.range (m + 1)) fun l _ ↦ hpair_lim j l
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      have heq_sum : (∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
            ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * Rem (((j : ℝ) - (l : ℝ)) * h)) =
          ‖wVec 0 h‖ ^ 2 := by
        have hsub : ∀ j l : ℕ,
            ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
              ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * Rem (((j : ℝ) - (l : ℝ)) * h) =
            ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
              ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * φ (((j : ℝ) - (l : ℝ)) * h) -
            ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) *
              ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)) * P (((j : ℝ) - (l : ℝ)) * h) :=
          fun _ _ ↦ by dsimp only [Rem]; ring
        simp_rw [hsub, Finset.sum_sub_distrib, hP_double0 h, sub_zero, hw_norm_sq 0 h]
      simp_rw [← Finset.mul_sum]; rw [heq_sum]
    have hseq_tendsto : Tendsto (fun p : ℕ ↦ ((2 : ℝ) ^ p)⁻¹) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun p ↦ Set.mem_Ioi.mpr (by positivity)⟩
      simpa [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have hseq_lim : Tendsto
        (fun p : ℕ ↦ (((2 : ℝ) ^ p)⁻¹)⁻¹ ^ (2 * m) * ‖wVec 0 (((2 : ℝ) ^ p)⁻¹)‖ ^ 2)
        atTop (𝓝 0) :=
      hnorm_lim.comp hseq_tendsto
    have hle_zero : ‖wVec 0 1‖ ^ 2 ≤ 0 := by
      refine ge_of_tendsto hseq_lim (Filter.Eventually.of_forall fun p ↦ ?_)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hv_dyadic p) 2
      have hpow_eq : (((2 : ℝ) ^ p) ^ m) ^ 2 = (((2 : ℝ) ^ p)⁻¹)⁻¹ ^ (2 * m) := by
        rw [inv_inv, ← pow_mul, mul_comm m 2]
      exact hsq.trans_eq (by rw [mul_pow, hpow_eq])
    linarith [pow_pos hv1_pos 2]

/-- For any `n : ℕ`, the open unit hypercube `(0, 1)^n` in `EuclideanSpace ℝ (Fin n)` is bounded. -/
theorem isBounded_Ioo_pi (n : ℕ) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1} :=
  (Metric.isCompact_Icc_pi n).isBounded.subset fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)

/-- For `n ≥ 1`, the open unit hypercube `(0, 1)^n` in `EuclideanSpace ℝ (Fin n)` satisfies the
interior cone condition. -/
theorem exists_hasInteriorConeCondition_Ioo_pi (n : ℕ) [NeZero n] :
    ∃ R > 0, ∃ θ ∈ Set.Ioo 0 (Real.pi / 2),
      Metric.HasInteriorConeCondition R θ
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1}
  have hconv : Convex ℝ U :=
    fun _ hx _ hy _ _ ha hb hab i ↦ convex_Ioo (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  have hopen : IsOpen U := by
    rw [show U = ⋂ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (0 : ℝ) 1 by
      ext x; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hne : U.Nonempty := ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ)), fun _ ↦ by
    change (1 / 2 : ℝ) ∈ Set.Ioo 0 1; constructor <;> norm_num⟩
  exact hconv.exists_hasInteriorConeCondition (isBounded_Ioo_pi n) (by rwa [hopen.interior_eq])

private lemma exists_grid_openUnitSquare {h₀ : ℝ} (hh₀ : 0 < h₀) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1}
    ∃ (M : ℕ) (_ : NeZero M) (x : Fin M × Fin M → Ω),
      Function.Injective x ∧ Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ ∧
      0 < Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ∧
      ∃ y : Ω, y ∉ Set.range x := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1}
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.sqrt 2 / h₀)
  let M : ℕ := N + 1
  have _ : NeZero M := ⟨Nat.succ_ne_zero N⟩
  have hM_pos : 0 < (M : ℝ) := by positivity
  let grid1D : Fin M → ℝ := fun a ↦ ((a.1 : ℝ) + 1 / 2) / (M : ℝ)
  have hgrid_mem : ∀ a : Fin M, grid1D a ∈ Set.Ioo (0 : ℝ) 1 := fun a ↦ by
    dsimp only [grid1D]
    have ha_lt : (a.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast a.2
    exact ⟨div_pos (by positivity) hM_pos, (div_lt_one hM_pos).mpr (by linarith)⟩
  have hgrid_inj : Function.Injective grid1D := fun a b hab ↦ by
    have heq := mul_right_cancel₀ hM_pos.ne' ((div_eq_div_iff hM_pos.ne' hM_pos.ne').mp hab)
    exact Fin.ext (Nat.cast_injective (by linarith : (a.1 : ℝ) = (b.1 : ℝ)))
  let x : Fin M × Fin M → Ω := fun p ↦
    ⟨WithLp.toLp 2 ![grid1D p.1, grid1D p.2], fun i ↦ by fin_cases i <;> simpa using hgrid_mem _⟩
  have hx_inj : Function.Injective x := fun p q hpq ↦ by
    have hv := congrArg (fun u : Ω ↦ u.1) hpq
    have h0 : (x p).1 0 = (x q).1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv
    have h1 : (x p).1 1 = (x q).1 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv
    exact Prod.ext (hgrid_inj (by simpa [x] using h0)) (hgrid_inj (by simpa [x] using h1))
  have hΩ_ne : Ω.Nonempty := ⟨(x (0, 0)).1, (x (0, 0)).2⟩
  have hh_le : Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ := by
    rw [Metric.fillDistance_le_iff hΩ_ne (isBounded_Ioo_pi 2)]
    intro z hz
    have hcoord : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a : Fin M, |t - grid1D a| ≤ 1 / (2 * (M : ℝ)) := by
      intro t ht
      let k : ℕ := min (Nat.floor (t * (M : ℝ))) N
      refine ⟨⟨k, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
      dsimp only [grid1D]
      have htM_nonneg : 0 ≤ t * (M : ℝ) := mul_nonneg ht.1.le hM_pos.le
      have hfloor_lt : Nat.floor (t * (M : ℝ)) < M :=
        (Nat.floor_lt htM_nonneg).mpr (by simpa using mul_lt_mul_of_pos_right ht.2 hM_pos)
      have hk_eq : k = Nat.floor (t * (M : ℝ)) := min_eq_left (Nat.le_of_lt_succ hfloor_lt)
      have hfl_le : (k : ℝ) ≤ t * (M : ℝ) := hk_eq ▸ Nat.floor_le htM_nonneg
      have hlt_fl : t * (M : ℝ) < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one (t * (M : ℝ))
      rw [show t - ((k : ℝ) + 1 / 2) / (M : ℝ) = (t * (M : ℝ) - ((k : ℝ) + 1 / 2)) / (M : ℝ) by
        field_simp, abs_div, abs_of_pos hM_pos]
      have habs : |t * (M : ℝ) - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact (div_le_div_of_nonneg_right habs hM_pos.le).trans_eq (by ring)
    obtain ⟨a₀, ha₀⟩ := hcoord (z 0) (hz 0)
    obtain ⟨a₁, ha₁⟩ := hcoord (z 1) (hz 1)
    have hmem_range : (x (a₀, a₁)).1 ∈ Set.range (fun j ↦ (x j).1) := ⟨(a₀, a₁), rfl⟩
    have hdist_le : dist z (x (a₀, a₁)).1 ≤ Real.sqrt 2 / (2 * (M : ℝ)) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hc0 : ‖(z - (x (a₀, a₁)).1) 0‖ ^ 2 ≤ (1 / (2 * (M : ℝ))) ^ 2 := by
        change ‖z 0 - grid1D a₀‖ ^ 2 ≤ _; rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha₀ 2
      have hc1 : ‖(z - (x (a₀, a₁)).1) 1‖ ^ 2 ≤ (1 / (2 * (M : ℝ))) ^ 2 := by
        change ‖z 1 - grid1D a₁‖ ^ 2 ≤ _; rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha₁ 2
      have hsum_le : ‖(z - (x (a₀, a₁)).1) 0‖ ^ 2 + ‖(z - (x (a₀, a₁)).1) 1‖ ^ 2 ≤
          2 * (1 / (2 * (M : ℝ))) ^ 2 :=
        (add_le_add hc0 hc1).trans_eq (two_mul _).symm
      refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
    have h2M_le : Real.sqrt 2 / (2 * (M : ℝ)) ≤ h₀ := by
      have hN_lt : (N : ℝ) < 2 * (M : ℝ) := by dsimp only [M]; push_cast; linarith
      have h1 : Real.sqrt 2 / h₀ < 2 * (M : ℝ) := hN_gt.trans hN_lt
      rw [div_lt_iff₀ hh₀] at h1; rw [div_le_iff₀ (by positivity)]; linarith
    exact (Metric.infDist_le_dist_of_mem hmem_range).trans (hdist_le.trans h2M_le)
  obtain ⟨R₀, _, θ₀, _, hcone_Ω⟩ := exists_hasInteriorConeCondition_Ioo_pi 2
  have hh_pos := Metric.fillDistance_pos_of_hasInteriorConeCondition hcone_Ω
    (isBounded_Ioo_pi 2) hΩ_ne (fun j ↦ (x j).1)
  have hΩ_inf : Ω.Infinite := fun hfin ↦
    Metric.not_hasInteriorConeCondition_of_finite hΩ_ne hfin R₀ θ₀ hcone_Ω
  obtain ⟨y_val, hy_mem, hy_not_range⟩ :=
    hΩ_inf.exists_notMem_finite (Set.finite_range fun j ↦ (x j).1)
  refine ⟨M, inferInstance, x, hx_inj, hh_le, hh_pos, ⟨y_val, hy_mem⟩, ?_⟩
  rintro ⟨j, hj⟩
  exact hy_not_range ⟨j, congrArg Subtype.val hj⟩

private lemma exists_residual_achieving_powerFunction {Ω ι : Type*} [Fintype ι]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    {x : ι → Ω} (hx : Function.Injective x) (y : Ω) :
    ∃ f : H, ‖f‖ = RKHS.powerFunction H x y ∧ (∀ i : ι, f (x i) = 0) ∧
      f y = (RKHS.powerFunction H x y) ^ 2 := by
  classical
  have hposDef : (RKHS.collocationMatrix H x).PosDef :=
    RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK_spd hx
  let ySec : ι → ℝ := fun i ↦ RKHS.kernel H (x i) y 1
  let f : H := RKHS.kerFun H y 1 - RKHS.kernelInterpolant H x ySec
  have hf_norm : ‖f‖ = RKHS.powerFunction H x y :=
    (RKHS.powerFunction_eq_norm_sub_kernelInterpolant hposDef y).symm
  have hf_nodes : ∀ i : ι, f (x i) = 0 := fun i ↦ by
    change (RKHS.kerFun H y 1 - RKHS.kernelInterpolant H x ySec) (x i) = 0
    rw [← RKHS.eval_apply (x i), map_sub, RKHS.eval_apply, RKHS.eval_apply,
      RKHS.kernelInterpolant_apply_node hposDef ySec i, RKHS.kerFun_apply]
    dsimp only [ySec]
    simp [sub_self]
  have horth : ⟪f, RKHS.kernelInterpolant H x ySec⟫_ℝ = 0 := by
    have hzero_nodes : ∀ j, (0 : H) (x j) = f (x j) := fun j ↦ by
      rw [← RKHS.eval_apply (x j), map_zero, hf_nodes j]
    simpa using RKHS.inner_sub_eq_zero_of_mem_nodalSubspace hzero_nodes
      (RKHS.kernelInterpolant_mem_nodalSubspace H x ySec)
  have hf_eval_y : f y = ‖f‖ ^ 2 := by
    have hker_inner : f y = ⟪f, RKHS.kerFun H y 1⟫_ℝ := by
      have h := (RKHS.kerFun_inner y (1 : ℝ) f).symm
      rw [RCLike.inner_apply, conj_trivial, mul_one, real_inner_comm] at h; exact h
    have hker_eq : RKHS.kerFun H y 1 = f + RKHS.kernelInterpolant H x ySec := by dsimp [f]; abel
    calc f y = ⟪f, RKHS.kerFun H y 1⟫_ℝ := hker_inner
      _ = ⟪f, f + RKHS.kernelInterpolant H x ySec⟫_ℝ := by rw [hker_eq]
      _ = ⟪f, f⟫_ℝ + ⟪f, RKHS.kernelInterpolant H x ySec⟫_ℝ := inner_add_right _ _ _
      _ = ‖f‖ ^ 2 := by rw [horth, add_zero, real_inner_self_eq_norm_sq]
  exact ⟨f, hf_norm, hf_nodes, hf_eval_y.trans (congrArg (· ^ 2) hf_norm)⟩

private lemma isStrictlyPosDefKernel_const_mul {Ω : Type*} {K : Ω → Ω → ℝ}
    (hK_spd : Matrix.IsStrictlyPosDefKernel K) {α : ℝ} (hα : 0 < α) :
    Matrix.IsStrictlyPosDefKernel (fun a b ↦ α * K a b) := by
  rw [Matrix.isStrictlyPosDefKernel_iff] at hK_spd ⊢
  refine ⟨fun a b ↦ by rw [hK_spd.1 a b], fun N pts hpts c hc ↦ ?_⟩
  have hpull : (∑ j, ∑ l, c j * c l * (α * K (pts j) (pts l))) =
      α * ∑ j, ∑ l, c j * c l * K (pts j) (pts l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]; exact mul_pos hα (hK_spd.2 N pts hpts c hc)

private lemma exists_kolmogorov_violation_of_posSemidef {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Ω → Ω → ℝ} (hK_spd : Matrix.IsStrictlyPosDefKernel K)
    {x : ι → Ω} (hx : Function.Injective x) {y : Ω} (hy : y ∉ Set.range x) (B : ℝ) :
    ∃ α > 0,
      ∀ hkα : Matrix.PosSemidef (fun a b ↦ α * K a b),
        let _ : RKHS ℝ hkα.KolmogorovSpace Ω ℝ := hkα.rkhs
        ∃ f : hkα.KolmogorovSpace,
          B * ‖f‖ < |f y - RKHS.kernelInterpolant hkα.KolmogorovSpace x (fun i ↦ f (x i)) y| := by
  let hk₁ := hK_spd.posSemidef
  let _ : RKHS ℝ hk₁.KolmogorovSpace Ω ℝ := hk₁.rkhs
  have hker₁ : Matrix.IsStrictlyPosDefKernel
      (fun a b : Ω ↦ RKHS.kernel hk₁.KolmogorovSpace a b 1) := by
    rw [show (fun a b : Ω ↦ RKHS.kernel hk₁.KolmogorovSpace a b 1) = K from
      funext fun a ↦ funext fun b ↦ hk₁.rkhs_kernel_one a b]
    exact hK_spd
  have hP₁_pos : 0 < RKHS.powerFunction hk₁.KolmogorovSpace x y :=
    RKHS.powerFunction_pos_of_notMem_range hk₁.KolmogorovSpace hker₁ hx hy
  set P₁ := RKHS.powerFunction hk₁.KolmogorovSpace x y
  let α : ℝ := (max B 0 / P₁) ^ 2 + 1
  have hα_pos : 0 < α := by positivity
  refine ⟨α, hα_pos, fun hkα ↦ ?_⟩
  let _ : RKHS ℝ hkα.KolmogorovSpace Ω ℝ := hkα.rkhs
  obtain ⟨f₁, hf₁_norm, hf₁_nodes, hf₁_y⟩ :=
    exists_residual_achieving_powerFunction hk₁.KolmogorovSpace hker₁ hx y
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hfeat_inner : ∀ a b : Ω,
      ⟪Real.sqrt α • hk₁.kolmogorovFeature a, Real.sqrt α • hk₁.kolmogorovFeature b⟫_ℝ =
        α * K a b := fun a b ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, hk₁.inner_kolmogorovFeature, ← mul_assoc,
      ← sq, Real.sq_sqrt hα_pos.le]
  have hdense : (Submodule.span ℝ (Set.range fun a : Ω ↦
      Real.sqrt α • hk₁.kolmogorovFeature a)).topologicalClosure = ⊤ := by
    have hspan_eq : Submodule.span ℝ (Set.range fun a : Ω ↦
        Real.sqrt α • hk₁.kolmogorovFeature a) =
        Submodule.span ℝ (Set.range hk₁.kolmogorovFeature) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨a, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      · rintro _ ⟨a, rfl⟩
        have hmem := Submodule.smul_mem
          (Submodule.span ℝ (Set.range fun b : Ω ↦ Real.sqrt α • hk₁.kolmogorovFeature b))
          (Real.sqrt α)⁻¹ (Submodule.subset_span ⟨a, rfl⟩)
        simpa [smul_smul, inv_mul_cancel₀ hsqrt_pos.ne'] using hmem
    rw [hspan_eq, hk₁.kolmogorovFeature_dense]
  let E := hkα.kolmogorovEquiv (fun a ↦ Real.sqrt α • hk₁.kolmogorovFeature a) hfeat_inner hdense
  let fα : hkα.KolmogorovSpace := E.symm (Real.sqrt α • f₁)
  have hfα_norm : ‖fα‖ = Real.sqrt α * P₁ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hsqrt_pos.le, hf₁_norm]
  have hfα_eval : ∀ z : Ω, fα z = α * f₁ z := fun z ↦ by
    rw [hkα.rkhs_apply, hk₁.rkhs_apply, ← E.inner_map_map, E.apply_symm_apply,
      hkα.kolmogorovEquiv_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt hα_pos.le]
  have hfα_nodes : (fun i ↦ fα (x i)) = 0 := by
    ext i; rw [hfα_eval (x i), hf₁_nodes i, mul_zero]; rfl
  have hinterp_zero : RKHS.kernelInterpolant hkα.KolmogorovSpace x (fun i ↦ fα (x i)) = 0 := by
    rw [hfα_nodes, RKHS.kernelInterpolant_def, RKHS.interpCoeffs_def, Matrix.mulVec_zero]; simp
  have hzero_y : (0 : hkα.KolmogorovSpace) y = 0 := by rw [← RKHS.eval_apply y, map_zero]
  refine ⟨fα, ?_⟩
  rw [hinterp_zero, hzero_y, sub_zero, hfα_eval y, hf₁_y,
    abs_of_nonneg (mul_nonneg hα_pos.le (sq_nonneg P₁)), hfα_norm]
  have hB_le : B ≤ max B 0 := le_max_left B 0
  have hmax_lt : max B 0 / P₁ < Real.sqrt α := by
    have hsq_lt : (max B 0 / P₁) ^ 2 < α := by dsimp [α]; linarith
    exact (Real.lt_sqrt (div_nonneg (le_max_right B 0) hP₁_pos.le)).mpr hsq_lt
  have hmul_lt : max B 0 < Real.sqrt α * P₁ := (div_lt_iff₀ hP₁_pos).mp hmax_lt
  calc B * (Real.sqrt α * P₁)
      ≤ max B 0 * (Real.sqrt α * P₁) :=
        mul_le_mul_of_nonneg_right hB_le (mul_nonneg hsqrt_pos.le hP₁_pos.le)
    _ < (Real.sqrt α * P₁) * (Real.sqrt α * P₁) :=
        mul_lt_mul_of_pos_right hmul_lt (mul_pos hsqrt_pos hP₁_pos)
    _ = (Real.sqrt α) ^ 2 * P₁ ^ 2 := by ring
    _ = α * P₁ ^ 2 := by rw [Real.sq_sqrt hα_pos.le]

/-- **Counterexample to Kernel-Independent Constants in RBF Native-Space Interpolation**: on the
open unit square `Ω = (0, 1)^2` (which is bounded and satisfies the interior cone condition),
there do NOT exist `h₀ > 0` and `C > 0` independent of `Φ` such that every strictly positive
definite `Φ ∈ MemHolderC2k 1 1` satisfies
`|f y - kernelInterpolant ... y| ≤ C * h ^ (3 / 2) * ‖f‖` for all finite nonempty injective
`x : ι → Ω` with `h ≤ h₀`, all `f` in the canonical Kolmogorov native space of `Φ` on `Ω`, and all
`y : Ω`. -/
theorem not_exists_kernelIndependent_rbfInterp_bound :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1}
    ¬ ∃ h₀ > 0, ∃ C > 0,
      ∀ {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
        (hΦ : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v))),
        MemHolderC2k 1 1 Φ →
        let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
          hΦ.posSemidef.submatrix Subtype.val
        let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
        ∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
          Function.Injective x →
          Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
          ∀ (f : hk.KolmogorovSpace) (y : Ω),
            |f y - RKHS.kernelInterpolant hk.KolmogorovSpace x (fun i ↦ f (x i)) y| ≤
              C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ (3 / 2 : ℝ) * ‖f‖ := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1}
  rintro ⟨h₀, hh₀_pos, C, _, huniv⟩
  obtain ⟨M, _, x, hx_inj, hh_le, _, y, hy_not⟩ := exists_grid_openUnitSquare hh₀_pos
  let Φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2)
  have hΦ₁_spd : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ₁ (u - v)) := by
    have hΦ₁_eq : (fun u v ↦ Φ₁ (u - v)) = RadialBasis.gaussianKernel 1 := by
      ext u v; simp [Φ₁, RadialBasis.gaussianKernel_def]
    rw [hΦ₁_eq]; exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel zero_lt_one
  have hΦ₁_smooth : ContDiff ℝ (3 : ℕ) Φ₁ := by
    have hnsq : ContDiff ℝ (3 : ℕ) (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) =
          fun z ↦ (z 0) ^ 2 + (z 1) ^ 2 := by
        ext z; rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2))
    exact hnsq.neg.exp
  have hΦ₁_mem : MemHolderC2k 1 1 Φ₁ := memHolderC2k_one_of_contDiff hΦ₁_smooth
  have hK₁_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ Φ₁ (a.1 - b.1)) :=
    hΦ₁_spd.comp_injective Subtype.val_injective
  set B := C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ (3 / 2 : ℝ)
  obtain ⟨α, hα_pos, hviol⟩ := exists_kolmogorov_violation_of_posSemidef hK₁_spd hx_inj hy_not B
  let Φα : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ α * Φ₁ z
  have hΦα_spd : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φα (u - v)) :=
    isStrictlyPosDefKernel_const_mul hΦ₁_spd hα_pos
  have hΦα_mem : MemHolderC2k 1 1 Φα := hΦ₁_mem.const_mul hα_pos.le
  obtain ⟨fα, hfα_gt⟩ := hviol (hΦα_spd.posSemidef.submatrix Subtype.val)
  exact not_lt_of_ge (huniv hΦα_spd hΦα_mem x hx_inj hh_le fα y) hfα_gt

end Papers.arxiv_2501_09381
