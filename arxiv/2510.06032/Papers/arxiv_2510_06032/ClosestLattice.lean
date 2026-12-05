module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalisation on Erdős
   Distinct Subset Sums Problem", arXiv:2510.06032, https://arxiv.org/abs/2510.06032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06032.LatticeMoments

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Closest Lattice Points: Finite-$n$ Disproofs and Asymptotic Repair of Lemma `\ref{lem:pnorm}`

This module formalizes the finite-$n$ disproofs and sharp asymptotic repair of Lemma
`\ref{lem:pnorm}` (`main.tex:138-143`):

## Main declarations

* `IsClosestLatticePoints`, `IsEnclosingRadius`: the $2^n$ integer lattice points closest to the
  origin in $\ell^p$ and their minimal enclosing ball radius $R$.
* `exists_isClosestLatticePoints_and_enclosingRadius`: joint existence (non-vacuity) of `2^n`
  closest lattice points and a minimal enclosing ball radius for every `k > 0`, `n`, `p > 0`.
* `lem_pnorm_counterexample_k1_p3_n1`, `lem_pnorm_counterexample_k2_p1_n2`: disproofs showing the
  exact finite-$n$ equality in Lemma `\ref{lem:pnorm}` fails for finite $n$.
* `card_int_inter_pNormBall_ge`: unit-cube covering lower bound on lattice points in $B_{k,p}(r)$.
* `enclosingRadius_bounds`: exact sandwich $|R_n - (2^n / C_{k,p})^{1/k}| \le \frac{k^{1/p}}{2}$.
* `closest_lattice_moment_tendsto_one`: sharp asymptotic repair of Lemma `\ref{lem:pnorm}`:
  $\frac{\sum_{s \in A_n} \|s\|_p^p}{2^n \frac{k}{k+p} R_n^p} \to 1$ as $n \to \infty$.

## Source correspondence

* `main.tex:138-143` (Lemma `\ref{lem:pnorm}`): `IsClosestLatticePoints`, `IsEnclosingRadius`,
  `exists_isClosestLatticePoints_and_enclosingRadius`, `lem_pnorm_counterexample_k1_p3_n1`,
  `lem_pnorm_counterexample_k2_p1_n2`, `enclosingRadius_bounds`,
  `closest_lattice_moment_tendsto_one`.

## Formalization Notes

* Lemma `\ref{lem:pnorm}` (`main.tex:138-143`) states the exact identity
  $\sum_{s \in A} \|s\|_p^p = 2^n \frac{k}{k+p} R^p$ for finite $n$, which fails due to lattice
  discretization (witnessed at $k=1, p=3, n=1$ and $k=2, p=1, n=2$);
  `closest_lattice_moment_tendsto_one` proves the sharp asymptotic ratio limit $1$
  as $n \to \infty$.
-/

public section

namespace Papers.arxiv_2510_06032

open MeasureTheory Real Filter

/-! ### Closest Lattice Points and Minimal Enclosing Radius -/

/-- A finset `A` of integer lattice points in `ℤ^k` is a set of `2^n` points closest to the origin
in the `p`-norm if `A.card = 2^n` and no point outside `A` is strictly closer than any point in
`A`. -/
@[expose]
def IsClosestLatticePoints (k n : ℕ) (p : ℝ) (A : Finset (Fin k → ℤ)) : Prop :=
  A.card = 2 ^ n ∧
    ∀ s ∈ A, ∀ t ∉ A,
      ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ≤
        ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (t j : ℝ))‖

theorem isClosestLatticePoints_def (k n : ℕ) (p : ℝ) (A : Finset (Fin k → ℤ)) :
    IsClosestLatticePoints k n p A ↔
      A.card = 2 ^ n ∧
        ∀ s ∈ A, ∀ t ∉ A,
          ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ≤
            ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (t j : ℝ))‖ :=
  Iff.rfl

/-- `R` is the radius of the smallest `p`-norm ball centered at the origin containing `A`. -/
@[expose]
def IsEnclosingRadius (k : ℕ) (p : ℝ) (A : Finset (Fin k → ℤ)) (R : ℝ) : Prop :=
  IsLeast {r : ℝ | ∀ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ≤ r} R

theorem isEnclosingRadius_def (k : ℕ) (p : ℝ) (A : Finset (Fin k → ℤ)) (R : ℝ) :
    IsEnclosingRadius k p A R ↔
      IsLeast {r : ℝ | ∀ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ≤ r} R :=
  Iff.rfl

/-- Existence (non-vacuity) of `2^n` closest integer lattice points in `ℤ^k` (`k > 0`) and their
minimal enclosing `p`-norm ball radius for every `p > 0`. -/
theorem exists_isClosestLatticePoints_and_enclosingRadius (k n : ℕ) (hk : 0 < k)
    {p : ℝ} (hp : 0 < p) :
    ∃ (A : Finset (Fin k → ℤ)) (R : ℝ),
      IsClosestLatticePoints k n p A ∧ IsEnclosingRadius k p A R := by
  classical
  let nrm : (Fin k → ℤ) → ℝ := fun z ↦ ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (z j : ℝ))‖
  let N : ℕ := 2 ^ n
  let B : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let j0 : Fin k := ⟨0, hk⟩
  let axis : ℕ → Fin k → ℤ := fun m j ↦ if j = j0 then (m : ℤ) else 0
  have haxis_inj : Function.Injective axis := fun m₁ m₂ h ↦ by
    have h0 := congr_fun h j0
    simp only [axis, ↓reduceIte] at h0
    exact Int.ofNat.inj h0
  let E : Finset (Fin k → ℤ) := (Finset.range N).image axis
  have hE_card : E.card = N := by
    rw [Finset.card_image_of_injective _ haxis_inj, Finset.card_range]
  have hEB : E ⊆ B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hm_le : (m : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Finset.mem_range.mp hm).le
    dsimp only [axis]
    split_ifs <;> omega
  have hE_nrm : ∀ z ∈ E, nrm z < (N : ℝ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hnrm_eq : nrm (axis m) = (m : ℝ) := by
      dsimp only [nrm]
      rw [norm_pNormSpace_eq hp]
      have hsum : ∑ j : Fin k, |(axis m j : ℝ)| ^ p = (m : ℝ) ^ p := by
        rw [Finset.sum_eq_single j0]
        · simp [axis]
        · intro j _ hne
          simp [axis, hne, Real.zero_rpow hp.ne']
        · intro hmem
          exact absurd (Finset.mem_univ j0) hmem
      rw [hsum, ← Real.rpow_mul (Nat.cast_nonneg m), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hnrm_eq]
    exact_mod_cast hm_lt
  have hout_nrm : ∀ t : Fin k → ℤ, t ∉ B → (N : ℝ) < nrm t := by
    intro t ht
    rw [Fintype.mem_piFinset] at ht
    push Not at ht
    rcases ht with ⟨j, hj⟩
    rw [Finset.mem_Icc] at hj
    have habs : (N : ℝ) + 1 ≤ |(t j : ℝ)| := by
      have h1 : (N : ℤ) + 1 ≤ |t j| := by
        rcases le_or_gt (0 : ℤ) (t j) with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      exact_mod_cast h1
    have hle : |(t j : ℝ)| ≤ nrm t := by
      dsimp only [nrm]
      rw [norm_pNormSpace_eq hp]
      have hsingle : |(t j : ℝ)| ^ p ≤ ∑ i : Fin k, |(t i : ℝ)| ^ p :=
        Finset.single_le_sum (f := fun i : Fin k ↦ |(t i : ℝ)| ^ p)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
      have hrpow := Real.rpow_le_rpow (by positivity) hsingle (by positivity : 0 ≤ 1 / p)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
      exact hrpow
    linarith
  have hbuild : ∀ m ≤ N, ∃ A ⊆ B, A.card = m ∧
      (∀ s ∈ A, ∀ t ∈ B \ A, nrm s ≤ nrm t) ∧ (∀ s ∈ A, nrm s < (N : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset B, Finset.card_empty, fun _ hs ↦ by simp at hs,
        fun _ hs ↦ by simp at hs⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨A, hAB, hAcard, hAmin, hAnrm⟩
      have hnot_sub : ¬E ⊆ A := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      rcases Finset.not_subset.mp hnot_sub with ⟨e, heE, heA⟩
      have heBA : e ∈ B \ A := Finset.mem_sdiff.mpr ⟨hEB heE, heA⟩
      obtain ⟨x, hxBA, hxmin⟩ := Finset.exists_min_image (B \ A) nrm ⟨e, heBA⟩
      have hxB : x ∈ B := (Finset.mem_sdiff.mp hxBA).1
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hxBA).2
      refine ⟨insert x A, Finset.insert_subset_iff.mpr ⟨hxB, hAB⟩,
        Finset.card_insert_of_notMem hxA |>.trans (by omega), ?_, ?_⟩
      · intro s hs t ht
        have htBA : t ∈ B \ A := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp ht).1, fun htA ↦ (Finset.mem_sdiff.mp ht).2
            (Finset.mem_insert_of_mem htA)⟩
        rcases Finset.mem_insert.mp hs with rfl | hsA
        · exact hxmin t htBA
        · exact hAmin s hsA t htBA
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsA
        · exact (hxmin e heBA).trans_lt (hE_nrm e heE)
        · exact hAnrm s hsA
  rcases hbuild N le_rfl with ⟨A, _, hAcard, hAmin, hAnrm⟩
  have hclosest : IsClosestLatticePoints k n p A := by
    refine ⟨hAcard, fun s hs t ht ↦ ?_⟩
    by_cases htB : t ∈ B
    · exact hAmin s hs t (Finset.mem_sdiff.mpr ⟨htB, ht⟩)
    · exact ((hAnrm s hs).trans (hout_nrm t htB)).le
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hAcard]; positivity)
  refine ⟨A, A.sup' hAne nrm, hclosest, ?_, ?_⟩
  · intro s hs
    exact Finset.le_sup' nrm hs
  · intro r hr
    exact Finset.sup'_le hAne nrm hr

/-! ### Finite-$n$ Counterexamples -/

/-- Finite-`n` counterexample at `k = 1`, `p = 3`, `n = 1`:
for any closest `2`-point subset `A ⊂ ℤ^1` with minimal enclosing radius `R`,
`∑ s ∈ A, ‖s‖_3^3 ≠ 2^1 * (1 / (1 + 3)) * R^3` (specifically `1 ≠ 1 / 2`). -/
theorem lem_pnorm_counterexample_k1_p3_n1 {A : Finset (Fin 1 → ℤ)} {R : ℝ}
    (hA : IsClosestLatticePoints 1 1 3 A) (hR : IsEnclosingRadius 1 3 A R) :
    (∑ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal 3) (fun j ↦ (s j : ℝ))‖ ^ (3 : ℝ)) ≠
      (2 : ℝ) ^ 1 * ((1 : ℝ) / ((1 : ℝ) + 3)) * R ^ (3 : ℝ) := by
  have hnorm_eq : ∀ z : Fin 1 → ℤ,
      ‖WithLp.toLp (ENNReal.ofReal 3) (fun j ↦ (z j : ℝ))‖ = |(z 0 : ℝ)| := by
    intro z
    rw [norm_pNormSpace_eq (by norm_num : (0 : ℝ) < 3)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by norm_num : (3 : ℝ) ≠ 0),
      Real.rpow_one]
  have hcard : A.card = 2 := by simpa using hA.1
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have h0_mem : (0 : Fin 1 → ℤ) ∈ A := by
    by_contra h0
    rcases hAne with ⟨s, hs⟩
    have hsne : s ≠ 0 := fun heq ↦ h0 (heq ▸ hs)
    have hle := hA.2 s hs 0 h0
    rw [hnorm_eq s, hnorm_eq 0] at hle
    have hsz : s 0 ≠ 0 := fun h ↦ hsne (by ext j; fin_cases j; exact h)
    have h1 : (1 : ℝ) ≤ |(s 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hsz
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero] at hle
    linarith
  let t1 : Fin 1 → ℤ := fun _ ↦ 1
  let t2 : Fin 1 → ℤ := fun _ ↦ -1
  have h_not_both : t1 ∉ A ∨ t2 ∉ A := by
    by_contra hboth
    push Not at hboth
    have hsub : ({(0 : Fin 1 → ℤ), t1, t2} : Finset (Fin 1 → ℤ)) ⊆ A := by
      simp [Finset.insert_subset_iff, h0_mem, hboth.1, hboth.2]
    have hcard3 : ({(0 : Fin 1 → ℤ), t1, t2} : Finset (Fin 1 → ℤ)).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    omega
  have hbound : ∀ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal 3) (fun j ↦ (s j : ℝ))‖ ≤ 1 := by
    intro s hs
    rcases h_not_both with h1 | h2
    · exact (hA.2 s hs t1 h1).trans (by rw [hnorm_eq t1]; norm_num [t1])
    · exact (hA.2 s hs t2 h2).trans (by rw [hnorm_eq t2]; norm_num [t2])
  have hA_erase : (A.erase 0).card = 1 := by
    rw [Finset.card_erase_of_mem h0_mem, hcard]
  rcases Finset.card_eq_one.mp hA_erase with ⟨s1, hs1_eq⟩
  have hs1_mem : s1 ∈ A := Finset.mem_of_mem_erase (hs1_eq ▸ Finset.mem_singleton_self s1)
  have hs1_ne : s1 ≠ 0 := Finset.ne_of_mem_erase (hs1_eq ▸ Finset.mem_singleton_self s1)
  have hs1_norm : ‖WithLp.toLp (ENNReal.ofReal 3) (fun j ↦ (s1 j : ℝ))‖ = 1 := by
    have hle1 := hbound s1 hs1_mem
    rw [hnorm_eq s1] at hle1 ⊢
    have hsz : s1 0 ≠ 0 := fun h ↦ hs1_ne (by ext j; fin_cases j; exact h)
    have hge1 : (1 : ℝ) ≤ |(s1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hsz
    linarith
  have hR_eq : R = 1 := by
    apply le_antisymm (hR.2 hbound)
    have := hR.1 s1 hs1_mem
    linarith [hs1_norm]
  have hsum :
      (∑ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal 3) (fun j ↦ (s j : ℝ))‖ ^ (3 : ℝ)) = 1 := by
    have hA_eq : A = insert 0 {s1} := by rw [← hs1_eq, Finset.insert_erase h0_mem]
    rw [hA_eq, Finset.sum_insert (by simp [hs1_ne.symm]), Finset.sum_singleton, hs1_norm,
      hnorm_eq 0]
    simp
  rw [hsum, hR_eq]
  norm_num

/-- Finite-`n` counterexample at `k = 2`, `p = 1`, `n = 2`:
for any closest `4`-point subset `A ⊂ ℤ^2` with minimal enclosing radius `R`,
`∑ s ∈ A, ‖s‖_1^1 ≠ 2^2 * (2 / (2 + 1)) * R^1` (specifically `3 ≠ 8 / 3`). -/
theorem lem_pnorm_counterexample_k2_p1_n2 {A : Finset (Fin 2 → ℤ)} {R : ℝ}
    (hA : IsClosestLatticePoints 2 2 1 A) (hR : IsEnclosingRadius 2 1 A R) :
    (∑ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (s j : ℝ))‖ ^ (1 : ℝ)) ≠
      (2 : ℝ) ^ 2 * ((2 : ℝ) / ((2 : ℝ) + 1)) * R ^ (1 : ℝ) := by
  have hnorm_eq : ∀ z : Fin 2 → ℤ,
      ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (z j : ℝ))‖ = |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
    intro z
    rw [norm_pNormSpace_eq (by norm_num : (0 : ℝ) < 1)]
    simp [Fin.sum_univ_two]
  have hcard : A.card = 4 := by simpa using hA.1
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hnorm_ge_one : ∀ z : Fin 2 → ℤ, z ≠ 0 →
      (1 : ℝ) ≤ ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (z j : ℝ))‖ := by
    intro z hz
    rw [hnorm_eq z]
    by_cases h0 : z 0 = 0
    · have h1 : z 1 ≠ 0 := fun h ↦ hz (by ext j; fin_cases j <;> simp [h0, h])
      have hge : (1 : ℝ) ≤ |(z 1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
      linarith [abs_nonneg (z 0 : ℝ)]
    · have hge : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      linarith [abs_nonneg (z 1 : ℝ)]
  have h0_mem : (0 : Fin 2 → ℤ) ∈ A := by
    by_contra h0
    rcases hAne with ⟨s, hs⟩
    have hsne : s ≠ 0 := fun heq ↦ h0 (heq ▸ hs)
    have hle := hA.2 s hs 0 h0
    have h0n : ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ ((0 : Fin 2 → ℤ) j : ℝ))‖ = 0 := by
      rw [hnorm_eq]; simp
    linarith [hnorm_ge_one s hsne]
  let u1 : Fin 2 → ℤ := ![1, 0]
  let u2 : Fin 2 → ℤ := ![-1, 0]
  let u3 : Fin 2 → ℤ := ![0, 1]
  let u4 : Fin 2 → ℤ := ![0, -1]
  let U : Finset (Fin 2 → ℤ) := {0, u1, u2, u3, u4}
  have hu_norm : ∀ u ∈ ({u1, u2, u3, u4} : Finset (Fin 2 → ℤ)),
      ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (u j : ℝ))‖ = 1 := by
    intro u hu
    rw [hnorm_eq u]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> norm_num [u1, u2, u3, u4]
  have hU_card : U.card = 5 := by decide
  have hex_out : ∃ t ∈ ({u1, u2, u3, u4} : Finset (Fin 2 → ℤ)), t ∉ A := by
    by_contra hall
    push Not at hall
    have hsub : U ⊆ A := by
      simp [U, Finset.insert_subset_iff, h0_mem, hall u1 (by simp), hall u2 (by simp),
        hall u3 (by simp), hall u4 (by simp)]
    have := Finset.card_le_card hsub
    omega
  have hle_one : ∀ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (s j : ℝ))‖ ≤ 1 := by
    intro s hs
    rcases hex_out with ⟨t, htU, htA⟩
    exact (hA.2 s hs t htA).trans (le_of_eq (hu_norm t htU))
  have hs_eq_one : ∀ s ∈ A.erase 0,
      ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (s j : ℝ))‖ = 1 := fun s hs ↦
    le_antisymm (hle_one s (Finset.mem_of_mem_erase hs))
      (hnorm_ge_one s (Finset.ne_of_mem_erase hs))
  have hA_erase_card : (A.erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem h0_mem, hcard]
  have hsum :
      (∑ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (s j : ℝ))‖ ^ (1 : ℝ)) = 3 := by
    rw [← Finset.add_sum_erase A _ h0_mem]
    have h0n :
        ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ ((0 : Fin 2 → ℤ) j : ℝ))‖ ^ (1 : ℝ) = 0 := by
      rw [hnorm_eq]; simp
    have hsum' :
        ∑ s ∈ A.erase 0,
            ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (s j : ℝ))‖ ^ (1 : ℝ) = 3 := by
      calc ∑ s ∈ A.erase 0, ‖WithLp.toLp (ENNReal.ofReal 1) (fun j ↦ (s j : ℝ))‖ ^ (1 : ℝ)
          = ∑ _ ∈ A.erase 0, (1 : ℝ) :=
            Finset.sum_congr rfl fun s hs ↦ by rw [hs_eq_one s hs, Real.rpow_one]
        _ = 3 := by simp [hA_erase_card]
    linarith
  have hR_eq : R = 1 := by
    apply le_antisymm (hR.2 hle_one)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase 0).card)
    have hs1 := hs_eq_one s hs
    have hRs := hR.1 s (Finset.mem_of_mem_erase hs)
    linarith
  rw [hsum, hR_eq]
  norm_num

/-! ### Covering Lower Bound, Enclosing Radius Bounds, and Asymptotic Repair -/

/-- Every point `x : Fin k → ℝ` belongs to the unit cube centered at its nearest integer lattice
point `fun j ↦ ⌊x j + 1 / 2⌋`. -/
theorem mem_unitCubeAt_round {k : ℕ} (x : Fin k → ℝ) :
    x ∈ unitCubeAt (fun j ↦ ((⌊x j + 1 / 2⌋ : ℤ) : ℝ)) := by
  rw [mem_unitCubeAt_iff]
  intro j
  constructor
  · linarith [Int.floor_le (x j + 1 / 2)]
  · linarith [Int.lt_floor_add_one (x j + 1 / 2)]

/-- Rounding `x ∈ pNormBall k p r` (`p ≥ 1`) to the nearest integer lattice point increases the
`p`-norm by at most `cubeRadius k p`. -/
theorem norm_round_le_of_mem_pNormBall {k : ℕ} {p r : ℝ} (hp : 1 ≤ p)
    {x : Fin k → ℝ} (hx : x ∈ pNormBall k p r) :
    ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ ((⌊x j + 1 / 2⌋ : ℤ) : ℝ))‖ ≤
      r + cubeRadius k p := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    fact_iff.mpr (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp)
  have hp0 : 0 < p := by linarith
  let z : Fin k → ℝ := fun j ↦ ((⌊x j + 1 / 2⌋ : ℤ) : ℝ)
  have hmem : x ∈ unitCubeAt z := mem_unitCubeAt_round x
  have hsub := norm_sub_le_cubeRadius_of_mem_unitCubeAt hp0 hmem
  have hneg : ‖WithLp.toLp (ENNReal.ofReal p) (z - x)‖ =
      ‖WithLp.toLp (ENNReal.ofReal p) (x - z)‖ := by
    have heq : WithLp.toLp (ENNReal.ofReal p) (z - x) =
        -WithLp.toLp (ENNReal.ofReal p) (x - z) := by
      ext j; simp
    rw [heq, norm_neg]
  have htri : ‖WithLp.toLp (ENNReal.ofReal p) z‖ ≤
      ‖WithLp.toLp (ENNReal.ofReal p) x‖ + ‖WithLp.toLp (ENNReal.ofReal p) (z - x)‖ := by
    have hsplit : WithLp.toLp (ENNReal.ofReal p) z =
        WithLp.toLp (ENNReal.ofReal p) x + WithLp.toLp (ENNReal.ofReal p) (z - x) := by
      ext j; simp
    rw [hsplit]
    exact norm_add_le _ _
  rw [mem_pNormBall_norm_iff] at hx
  linarith

/-- Unit-cube covering lower bound: for `k > 0`, `p ≥ 1`, and `r ≥ cubeRadius k p`, any finset
`A ⊂ ℤ^k` covering all lattice points of `p`-norm at most `r` has cardinality at least
`V_{k,p}(r - cubeRadius k p)`. -/
theorem card_int_inter_pNormBall_ge {k : ℕ} (hk : 0 < k) {p r : ℝ} (hp : 1 ≤ p)
    (hr : cubeRadius k p ≤ r) {A : Finset (Fin k → ℤ)}
    (hcover : ∀ z : Fin k → ℤ,
      ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (z j : ℝ))‖ ≤ r → z ∈ A) :
    pNormBallVolume k p (r - cubeRadius k p) ≤ (A.card : ℝ) := by
  have hsub : pNormBall k p (r - cubeRadius k p) ⊆
      ⋃ z ∈ A, unitCubeAt (fun j ↦ (z j : ℝ)) := by
    intro x hx
    let z : Fin k → ℤ := fun j ↦ ⌊x j + 1 / 2⌋
    have hz_norm := norm_round_le_of_mem_pNormBall hp hx
    have hz_le : ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (z j : ℝ))‖ ≤ r := by linarith
    refine Set.mem_iUnion₂.mpr ⟨z, hcover z hz_le, mem_unitCubeAt_round x⟩
  have hvol_union :
      volume (⋃ z ∈ A, unitCubeAt (fun j ↦ (z j : ℝ))) ≤ (A.card : ENNReal) := by
    calc volume (⋃ z ∈ A, unitCubeAt (fun j ↦ (z j : ℝ)))
        ≤ ∑ z ∈ A, volume (unitCubeAt (fun j ↦ (z j : ℝ))) := measure_biUnion_finset_le _ _
      _ = (A.card : ENNReal) := by simp [volume_unitCubeAt]
  have hvol_le :
      ENNReal.ofReal (pNormBallVolume k p (r - cubeRadius k p)) ≤ (A.card : ENNReal) := by
    rw [← volume_pNormBall hk hp (sub_nonneg.mpr hr)]
    exact (measure_mono hsub).trans hvol_union
  rw [← ENNReal.ofReal_natCast A.card] at hvol_le
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hvol_le

private lemma norm_lt_enclosingRadius_mem {k n : ℕ} {p R : ℝ} {A : Finset (Fin k → ℤ)}
    (hA : IsClosestLatticePoints k n p A) (hR : IsEnclosingRadius k p A R)
    {z : Fin k → ℤ} (hz : ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (z j : ℝ))‖ < R) :
    z ∈ A := by
  by_contra hzA
  have hbound : ∀ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ≤
      ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (z j : ℝ))‖ :=
    fun s hs ↦ hA.2 s hs z hzA
  have hRle := hR.2 hbound
  linarith

/-- Non-asymptotic sandwich for the minimal enclosing radius `R` of `2^n` closest lattice points:
`|R - (2^n / C_{k,p})^(1/k)| ≤ cubeRadius k p = k^(1/p) / 2`. -/
theorem enclosingRadius_bounds {k n : ℕ} (hk : 0 < k) {p R : ℝ} (hp : 1 ≤ p)
    {A : Finset (Fin k → ℤ)} (hA : IsClosestLatticePoints k n p A)
    (hR : IsEnclosingRadius k p A R) :
    ((2 : ℝ) ^ n / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ)) - cubeRadius k p ≤ R ∧
      R ≤ ((2 : ℝ) ^ n / pNormBallUnitCoeff k p) ^ (1 / (k : ℝ)) + cubeRadius k p := by
  classical
  have hp0 : 0 < p := by linarith
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let C := pNormBallUnitCoeff k p
  have hC : 0 < C := pNormBallUnitCoeff_pos hp0
  let δ := cubeRadius k p
  let R_N : ℝ := ((2 : ℝ) ^ n / C) ^ (1 / (k : ℝ))
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; positivity)
  have hR0 : 0 ≤ R := by
    rcases hAne with ⟨s, hs⟩
    exact (pNorm_nonneg hp0 _).trans (hR.1 s hs)
  have hlow_vol : (2 : ℝ) ^ n ≤ pNormBallVolume k p (R + δ) := by
    let S : Finset (Fin k → ℝ) := A.image (fun (z : Fin k → ℤ) (j : Fin k) ↦ (z j : ℝ))
    have hinj : Function.Injective (fun (z : Fin k → ℤ) (j : Fin k) ↦ (z j : ℝ)) := by
      intro z₁ z₂ hz
      ext j
      exact Int.cast_injective (congr_fun hz j)
    have hScard : S.card = 2 ^ n := by
      rw [Finset.card_image_of_injective A hinj, hA.1]
    have hS : ∀ s ∈ S, ∃ z : Fin k → ℤ, ∀ j, s j = (z j : ℝ) - (0 : Fin k → ℝ) j := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
      exact ⟨z, fun j ↦ by simp⟩
    have hfilt : S.filter (fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ≤ R) = S := by
      rw [Finset.filter_eq_self]
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨z, hzA, rfl⟩
      exact hR.1 z hzA
    have hpack := card_shiftedLattice_inter_pNormBall_le hk hp hR0 0 S hS
    rw [hfilt, hScard] at hpack
    exact_mod_cast hpack
  have hleft : R_N - δ ≤ R := by
    have hpow_le : (2 : ℝ) ^ n / C ≤ (R + δ) ^ k := by
      rw [div_le_iff₀ hC]
      rw [pNormBallVolume_def] at hlow_vol
      linarith
    have hRδ0 : 0 ≤ R + δ := add_nonneg hR0 (cubeRadius_nonneg k p)
    have hrpow_le : R_N ≤ ((R + δ) ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
    have hrpow_eq : ((R + δ) ^ k) ^ (1 / (k : ℝ)) = R + δ := by
      rw [← Real.rpow_natCast (R + δ) k, ← Real.rpow_mul hRδ0, mul_one_div_cancel hk_real.ne',
        Real.rpow_one]
    linarith
  have hright : R ≤ R_N + δ := by
    by_cases hδR : R ≤ δ
    · have hRN0 : 0 ≤ R_N := Real.rpow_nonneg (by positivity) _
      linarith
    · push Not at hδR
      have hvol_le : pNormBallVolume k p (R - δ) ≤ (2 : ℝ) ^ n := by
        have hlt_le : ∀ m : ℕ,
            pNormBallVolume k p ((1 - 1 / ((m : ℝ) + 2)) * (R - δ)) ≤ (2 : ℝ) ^ n := by
          intro m
          let hm1 : ℝ := (m : ℝ) + 2
          have hmpos : 0 < hm1 := by positivity
          have hm2 : 1 < hm1 := by dsimp only [hm1]; linarith
          let t : ℝ := (1 - 1 / hm1) * (R - δ)
          let r : ℝ := t + δ
          have ht0 : 0 ≤ t := by
            have : 0 ≤ 1 - 1 / hm1 := sub_nonneg.mpr (div_le_one_of_le₀ hm2.le hmpos.le)
            exact mul_nonneg this (sub_pos.mpr hδR).le
          have hr_lt : r < R := by
            have h1 : (1 - 1 / hm1) * (R - δ) < 1 * (R - δ) := by
              refine mul_lt_mul_of_pos_right ?_ (sub_pos.mpr hδR)
              linarith [div_pos one_pos hmpos]
            dsimp only [r, t]
            linarith
          have hcov : ∀ z : Fin k → ℤ,
              ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (z j : ℝ))‖ ≤ r → z ∈ A :=
            fun z hz ↦ norm_lt_enclosingRadius_mem hA hR (hz.trans_lt hr_lt)
          have hge := card_int_inter_pNormBall_ge hk hp (le_add_of_nonneg_left ht0) hcov
          have hrsub : r - δ = t := by dsimp only [r]; ring
          rw [hrsub, hA.1] at hge
          dsimp only [t, hm1] at hge
          simpa using hge
        have htend :
            Tendsto (fun m : ℕ ↦ pNormBallVolume k p ((1 - 1 / ((m : ℝ) + 2)) * (R - δ)))
              atTop (nhds (pNormBallVolume k p (R - δ))) := by
          have hm_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have hcoef : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) * (R - δ))
              atTop (nhds ((1 - 0) * (R - δ))) :=
            (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hm_top)).mul_const (R - δ)
          rw [sub_zero, one_mul] at hcoef
          have hcont : Continuous (fun u : ℝ ↦ pNormBallVolume k p u) := by
            simp_rw [pNormBallVolume_def]
            exact continuous_const.mul (continuous_pow k)
          exact (hcont.tendsto (R - δ)).comp hcoef
        exact le_of_tendsto htend (Filter.Eventually.of_forall hlt_le)
      have hpow_le : (R - δ) ^ k ≤ (2 : ℝ) ^ n / C := by
        rw [le_div_iff₀ hC]
        rw [pNormBallVolume_def] at hvol_le
        linarith
      have hrpow_le : ((R - δ) ^ k) ^ (1 / (k : ℝ)) ≤ R_N :=
        Real.rpow_le_rpow (pow_nonneg (sub_pos.mpr hδR).le k) hpow_le (by positivity)
      have hrpow_eq : ((R - δ) ^ k) ^ (1 / (k : ℝ)) = R - δ := by
        rw [← Real.rpow_natCast (R - δ) k, ← Real.rpow_mul (sub_pos.mpr hδR).le,
          mul_one_div_cancel hk_real.ne', Real.rpow_one]
      linarith
  exact ⟨hleft, hright⟩

private lemma sum_rpow_le_closest_packing {k n : ℕ} (hk : 0 < k) {p R : ℝ} (hp : 1 ≤ p)
    {A : Finset (Fin k → ℤ)} (hA : IsClosestLatticePoints k n p A)
    (hR : IsEnclosingRadius k p A R) (hδ : cubeRadius k p ≤ R) :
    ∑ s ∈ A, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ^ p ≤
      (2 : ℝ) ^ n * R ^ p -
        (p / ((k : ℝ) + p)) * pNormBallUnitCoeff k p * (R - cubeRadius k p) ^ ((k : ℝ) + p) := by
  classical
  have hp0 : 0 < p := by linarith
  let C := pNormBallUnitCoeff k p
  have hC : 0 < C := pNormBallUnitCoeff_pos hp0
  let δ := cubeRadius k p
  have hR0 : 0 ≤ R := (cubeRadius_nonneg k p).trans hδ
  let f : ℝ → ℝ := fun t ↦ p * t ^ (p - 1)
  let nrm : (Fin k → ℤ) → ℝ := fun s ↦ ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖
  have hsum_eq_int :
      ∑ s ∈ A, nrm s ^ p =
        (2 : ℝ) ^ n * R ^ p - ∫ t in (0 : ℝ)..R, ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t := by
    have hstep :
        ∑ s ∈ A, nrm s ^ p = (2 : ℝ) ^ n * R ^ p - ∑ s ∈ A, (R ^ p - nrm s ^ p) := by
      have hsub : ∑ s ∈ A, (R ^ p - nrm s ^ p) = (2 : ℝ) ^ n * R ^ p - ∑ s ∈ A, nrm s ^ p := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA.1]
        norm_cast
      linarith
    have hint_s : ∀ s ∈ A, IntervalIntegrable ((Set.Ici (nrm s)).indicator f) volume 0 R :=
      fun _ _ ↦ intervalIntegrable_indicator_of_intervalIntegrable hR0
        (intervalIntegrable_rpow_sub_one hp) measurableSet_Ici
    have hsum_int :
        ∑ s ∈ A, (R ^ p - nrm s ^ p) =
          ∫ t in (0 : ℝ)..R, ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t := by
      rw [intervalIntegral.integral_finsetSum hint_s]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 : 0 ≤ nrm s := pNorm_nonneg hp0 _
      have hsR : nrm s ≤ R := hR.1 s hs
      have hf2 := intervalIntegral_mul_rpow (a := (0 : ℝ)) (b := R) hp
      rw [Real.zero_rpow hp0.ne', sub_zero] at hf2
      have hind_eq :
          ∫ t in (0 : ℝ)..R, (Set.Ici (nrm s)).indicator f t =
            (∫ t in (0 : ℝ)..R, f t) - ∫ t in (0 : ℝ)..R, (Set.Iio (nrm s)).indicator f t := by
        have hint_io : IntervalIntegrable ((Set.Iio (nrm s)).indicator f) volume 0 R :=
          intervalIntegrable_indicator_of_intervalIntegrable hR0
            (intervalIntegrable_rpow_sub_one hp) measurableSet_Iio
        have hadd := intervalIntegral.integral_add (hint_s s hs) hint_io
        have hcongr :
            ∫ t in (0 : ℝ)..R,
              ((Set.Ici (nrm s)).indicator f t + (Set.Iio (nrm s)).indicator f t) =
              ∫ t in (0 : ℝ)..R, f t := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          by_cases ht : nrm s ≤ t
          · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht),
              Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr ht)), add_zero]
          · rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr ht),
              Set.indicator_of_mem (Set.mem_Iio.mpr (not_le.mp ht)), zero_add]
        linarith
      rw [hind_eq, hf2, intervalIntegral_indicator_Iio_rpow hs0 hR0 hp, min_eq_left hsR]
    linarith
  have hpt_eq : ∀ t : ℝ,
      (∑ s ∈ A, (Set.Ici (nrm s)).indicator f t) =
        f t * ((A.filter (fun s ↦ nrm s ≤ t)).card : ℝ) := by
    intro t
    calc ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t
        = ∑ s ∈ A, if nrm s ≤ t then f t else 0 := Finset.sum_congr rfl fun _ _ ↦ rfl
      _ = ∑ _ ∈ A.filter (fun s ↦ nrm s ≤ t), f t := by rw [Finset.sum_filter]
      _ = ((A.filter (fun s ↦ nrm s ≤ t)).card : ℝ) * f t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = f t * ((A.filter (fun s ↦ nrm s ≤ t)).card : ℝ) := by ring
  have hint_sum :
      IntervalIntegrable (fun t : ℝ ↦ ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t) volume 0 R := by
    have hsum_fn :
        (fun t : ℝ ↦ ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t) =
          ∑ s ∈ A, (Set.Ici (nrm s)).indicator f := by
      ext t; simp
    rw [hsum_fn]
    refine IntervalIntegrable.sum A fun _ _ ↦ ?_
    exact intervalIntegrable_indicator_of_intervalIntegrable hR0
      (intervalIntegrable_rpow_sub_one hp) measurableSet_Ici
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t) volume 0 δ :=
    hint_sum.mono_set (by
      rw [Set.uIcc_of_le (cubeRadius_nonneg k p), Set.uIcc_of_le hR0]
      exact Set.Icc_subset_Icc_right hδ)
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t) volume δ R :=
    hint_sum.mono_set (by
      rw [Set.uIcc_of_le hδ, Set.uIcc_of_le hR0]
      exact Set.Icc_subset_Icc_left (cubeRadius_nonneg k p))
  have hsplit_int := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hpart1_nonneg :
      0 ≤ ∫ t in (0 : ℝ)..δ, ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t := by
    refine intervalIntegral.integral_nonneg (cubeRadius_nonneg k p) fun t ht ↦ ?_
    rw [hpt_eq t]
    have hft : 0 ≤ f t := mul_nonneg hp0.le (Real.rpow_nonneg ht.1 _)
    positivity
  have hpart2_ge :
      (p / ((k : ℝ) + p)) * C * (R - δ) ^ ((k : ℝ) + p) ≤
        ∫ t in δ..R, ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t := by
    have hint_lhs :
        IntervalIntegrable (fun t : ℝ ↦ p * (t - δ) ^ (p - 1) * pNormBallVolume k p (t - δ))
          volume δ R := by
      simp_rw [pNormBallVolume_def]
      have hcont : ContinuousOn
          (fun t : ℝ ↦ p * (t - δ) ^ (p - 1) * (pNormBallUnitCoeff k p * (t - δ) ^ k))
          (Set.uIcc δ R) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith))).mul
            (continuous_const.mul ((continuous_id.sub continuous_const).pow k))).continuousOn
      exact hcont.intervalIntegrable
    have hpoint :
        ∀ᵐ t ∂volume.restrict (Set.Icc δ R),
          p * (t - δ) ^ (p - 1) * pNormBallVolume k p (t - δ) ≤
            ∑ s ∈ A, (Set.Ici (nrm s)).indicator f t := by
      have hae : ∀ᵐ t ∂volume, t ≠ R := ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ R} = 0)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hae] with t ht htR
      have ht_ge : δ ≤ t := ht.1
      have ht_lt : t < R := lt_of_le_of_ne ht.2 htR
      rw [hpt_eq t]
      have hcov : ∀ z : Fin k → ℤ, nrm z ≤ t → z ∈ A.filter (fun s ↦ nrm s ≤ t) :=
        fun z hz ↦ Finset.mem_filter.mpr ⟨norm_lt_enclosingRadius_mem hA hR (hz.trans_lt ht_lt), hz⟩
      have hcard := card_int_inter_pNormBall_ge hk hp ht_ge hcov
      have hf_ge : p * (t - δ) ^ (p - 1) ≤ f t := by
        dsimp only [f]
        refine mul_le_mul_of_nonneg_left ?_ hp0.le
        exact Real.rpow_le_rpow (sub_nonneg.mpr ht_ge) (by linarith [cubeRadius_nonneg k p])
          (by linarith)
      have hvol0 : 0 ≤ pNormBallVolume k p (t - δ) :=
        pNormBallVolume_nonneg hp0 (sub_nonneg.mpr ht_ge)
      have hfg0 : 0 ≤ f t :=
        mul_nonneg hp0.le (Real.rpow_nonneg ((cubeRadius_nonneg k p).trans ht_ge) _)
      calc p * (t - δ) ^ (p - 1) * pNormBallVolume k p (t - δ)
          ≤ f t * pNormBallVolume k p (t - δ) := mul_le_mul_of_nonneg_right hf_ge hvol0
        _ ≤ f t * ((A.filter (fun s ↦ nrm s ≤ t)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard hfg0
    have hmono := intervalIntegral.integral_mono_ae_restrict hδ hint_lhs hi2 hpoint
    have heval :
        ∫ t in δ..R, p * (t - δ) ^ (p - 1) * pNormBallVolume k p (t - δ) =
          (p / ((k : ℝ) + p)) * C * (R - δ) ^ ((k : ℝ) + p) := by
      have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hcongr :
          ∫ t in δ..R, p * (t - δ) ^ (p - 1) * pNormBallVolume k p (t - δ) =
            ∫ t in δ..R, (p * C) * (t - δ) ^ ((k : ℝ) + p - 1) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hδ] at ht
        rcases eq_or_lt_of_le ht.1 with heq | hpos
        · have h0 : t - δ = 0 := sub_eq_zero.mpr heq.symm
          rw [pNormBallVolume_def, h0]
          have hpow0 : (0 : ℝ) ^ k = 0 := zero_pow hk.ne'
          have hkp0 : (k : ℝ) + p - 1 ≠ 0 := by linarith
          rw [hpow0, mul_zero, mul_zero, Real.zero_rpow hkp0, mul_zero]
        · have hsub_pos : 0 < t - δ := sub_pos.mpr hpos
          have hsplit : (t - δ) ^ ((k : ℝ) + p - 1) = (t - δ) ^ k * (t - δ) ^ (p - 1) := by
            have h1 : (k : ℝ) + p - 1 = (k : ℝ) + (p - 1) := by ring
            rw [h1, Real.rpow_add hsub_pos, Real.rpow_natCast]
          rw [pNormBallVolume_def, hsplit]
          dsimp only [C]
          ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (f := fun u : ℝ ↦ u ^ ((k : ℝ) + p - 1)) δ,
        sub_self, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
      have hadd : (k : ℝ) + p - 1 + 1 = (k : ℝ) + p := by ring
      rw [hadd]
      ring
    exact heval ▸ hmono
  linarith

/-- Sharp asymptotic moment ratio for `2^n` closest lattice points: for any sequence `A n` of
`2^n` closest integer lattice points in `ℤ^k` (`k > 0`, `p ≥ 1`) with minimal enclosing ball
radii `R n`,
$$\frac{\sum_{s \in A_n} \|s\|_p^p}{2^n \cdot \frac{k}{k+p} \cdot R_n^p} \to 1
\quad \text{as } n \to \infty.$$ -/
theorem closest_lattice_moment_tendsto_one {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 1 ≤ p)
    (A : ℕ → Finset (Fin k → ℤ)) (R : ℕ → ℝ)
    (hA : ∀ n, IsClosestLatticePoints k n p (A n))
    (hR : ∀ n, IsEnclosingRadius k p (A n) (R n)) :
    Tendsto (fun n : ℕ ↦
        (∑ s ∈ A n, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ^ p) /
          ((2 : ℝ) ^ n * ((k : ℝ) / ((k : ℝ) + p)) * (R n) ^ p))
      atTop (nhds 1) := by
  classical
  have hp0 : 0 < p := by linarith
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let C := pNormBallUnitCoeff k p
  have hC : 0 < C := pNormBallUnitCoeff_pos hp0
  let δ := cubeRadius k p
  have hδpos : 0 < δ := cubeRadius_pos hk p
  let R_N : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ n / C) ^ (1 / (k : ℝ))
  have hRN_pos : ∀ n, 0 < R_N n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hRN_top : Tendsto R_N atTop atTop := tendsto_two_pow_div_rpow hk hp0
  have h_bounds : ∀ n, R_N n - δ ≤ R n ∧ R n ≤ R_N n + δ :=
    fun n ↦ enclosingRadius_bounds hk hp (hA n) (hR n)
  have h_inv_RN : Tendsto (fun n ↦ δ / R_N n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hRN_top
  have h_R_div_RN : Tendsto (fun n ↦ R n / R_N n) atTop (nhds 1) := by
    have hlow : ∀ n, 1 - δ / R_N n ≤ R n / R_N n := fun n ↦ by
      have h1 : (R_N n - δ) / R_N n ≤ R n / R_N n :=
        div_le_div_of_nonneg_right (h_bounds n).1 (hRN_pos n).le
      have h2 : (R_N n - δ) / R_N n = 1 - δ / R_N n := by
        field_simp [(hRN_pos n).ne']
      linarith
    have hupp : ∀ n, R n / R_N n ≤ 1 + δ / R_N n := fun n ↦ by
      have h1 : R n / R_N n ≤ (R_N n + δ) / R_N n :=
        div_le_div_of_nonneg_right (h_bounds n).2 (hRN_pos n).le
      have h2 : (R_N n + δ) / R_N n = 1 + δ / R_N n := by
        field_simp [(hRN_pos n).ne']
      linarith
    have htl : Tendsto (fun n ↦ 1 - δ / R_N n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub h_inv_RN)
    have htu : Tendsto (fun n ↦ 1 + δ / R_N n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add h_inv_RN)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le htl htu hlow hupp
  have h_RN_div_R : Tendsto (fun n ↦ R_N n / R n) atTop (nhds 1) := by
    have hinv : Tendsto (fun n ↦ (R n / R_N n)⁻¹) atTop (nhds 1) := by
      simpa using h_R_div_RN.inv₀ one_ne_zero
    simpa [inv_div] using hinv
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (h_bounds n).1) (hRN_top.atTop_add tendsto_const_nhds)
  have h_inv_R : Tendsto (fun n ↦ δ / R n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hR_top
  let kp : ℝ := (k : ℝ) / ((k : ℝ) + p)
  have hkp : 0 < kp := by dsimp only [kp]; positivity
  let L : ℕ → ℝ := fun n ↦ (R_N n / R n) ^ p * (((1 - δ / R_N n) ^ p - p / ((k : ℝ) + p)) / kp)
  let U : ℕ → ℝ := fun n ↦
    (1 - (p / ((k : ℝ) + p)) * ((R n - δ) / R_N n) ^ k * (1 - δ / R n) ^ p) / kp
  have hL_tendsto : Tendsto L atTop (nhds 1) := by
    have h1 : Tendsto (fun n ↦ (R_N n / R n) ^ p) atTop (nhds ((1 : ℝ) ^ p)) :=
      h_RN_div_R.rpow tendsto_const_nhds (Or.inl one_ne_zero)
    have h2 : Tendsto (fun n ↦ (1 - δ / R_N n) ^ p) atTop (nhds ((1 : ℝ) ^ p)) := by
      have h2a : Tendsto (fun n ↦ 1 - δ / R_N n) atTop (nhds (1 : ℝ)) := by
        simpa using (tendsto_const_nhds.sub h_inv_RN)
      exact h2a.rpow tendsto_const_nhds (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h1 h2
    have h3 : Tendsto (fun n ↦ ((1 - δ / R_N n) ^ p - p / ((k : ℝ) + p)) / kp) atTop
        (nhds ((1 - p / ((k : ℝ) + p)) / kp)) :=
      (h2.sub tendsto_const_nhds).div_const kp
    have hlim : (1 : ℝ) * ((1 - p / ((k : ℝ) + p)) / kp) = 1 := by
      dsimp only [kp]
      have hden : (k : ℝ) + p ≠ 0 := by positivity
      field_simp [hden, hk_real.ne']
      ring
    exact hlim ▸ (h1.mul h3)
  have hU_tendsto : Tendsto U atTop (nhds 1) := by
    have h1a : Tendsto (fun n ↦ (R n - δ) / R_N n) atTop (nhds 1) := by
      have heq : (fun n ↦ (R n - δ) / R_N n) = fun n ↦ R n / R_N n - δ / R_N n := by
        ext n; ring
      rw [heq]
      simpa using h_R_div_RN.sub h_inv_RN
    have h1 : Tendsto (fun n ↦ ((R n - δ) / R_N n) ^ k) atTop (nhds (1 : ℝ)) := by
      simpa using h1a.pow k
    have h2 : Tendsto (fun n ↦ (1 - δ / R n) ^ p) atTop (nhds ((1 : ℝ) ^ p)) := by
      have h2a : Tendsto (fun n ↦ 1 - δ / R n) atTop (nhds (1 : ℝ)) := by
        simpa using (tendsto_const_nhds.sub h_inv_R)
      exact h2a.rpow tendsto_const_nhds (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h2
    have h3 : Tendsto
        (fun n ↦ (1 - (p / ((k : ℝ) + p)) * ((R n - δ) / R_N n) ^ k * (1 - δ / R n) ^ p) / kp)
        atTop (nhds ((1 - (p / ((k : ℝ) + p)) * 1 * 1) / kp)) :=
      ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul h1).mul h2))).div_const kp
    have hlim : (1 - (p / ((k : ℝ) + p)) * 1 * 1) / kp = 1 := by
      dsimp only [kp]
      have hden : (k : ℝ) + p ≠ 0 := by positivity
      field_simp [hden, hk_real.ne']
      ring
    exact hlim ▸ h3
  have hev : ∀ᶠ n in atTop, 3 * δ ≤ R_N n := hRN_top.eventually_ge_atTop (3 * δ)
  have hle_L : ∀ᶠ n in atTop, L n ≤
      (∑ s ∈ A n, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ^ p) /
        ((2 : ℝ) ^ n * kp * (R n) ^ p) := by
    refine hev.mono fun n hn ↦ ?_
    have hδ_RN : δ ≤ R_N n := by linarith
    have hR_gt_δ : δ < R n := by linarith [(h_bounds n).1]
    have hR_pos : 0 < R n := hδpos.trans hR_gt_δ
    have hden_pos : 0 < (2 : ℝ) ^ n * kp * (R n) ^ p := by positivity
    let S : Finset (Fin k → ℝ) := (A n).image (fun (z : Fin k → ℤ) (j : Fin k) ↦ (z j : ℝ))
    have hinj : Function.Injective (fun (z : Fin k → ℤ) (j : Fin k) ↦ (z j : ℝ)) := by
      intro z₁ z₂ hz
      ext j
      exact Int.cast_injective (congr_fun hz j)
    have hScard : S.card = 2 ^ n := by
      rw [Finset.card_image_of_injective (A n) hinj, (hA n).1]
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
    have hS : ∀ s ∈ S, ∃ z : Fin k → ℤ, ∀ j, s j = (z j : ℝ) - (0 : Fin k → ℝ) j := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
      exact ⟨z, fun j ↦ by simp⟩
    have hScard_real : (S.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hScard
    have hδ' : δ ≤ ((S.card : ℝ) / C) ^ (1 / (k : ℝ)) := by
      simpa [R_N, hScard_real] using hδ_RN
    have hpack := sum_rpow_ge_integral_packing hk hp 0 S hSne hS hδ'
    have hsum_eq :
        ∑ s ∈ S, ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p =
          ∑ s ∈ A n, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ^ p := by
      rw [Finset.sum_image (f := fun s : Fin k → ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal p) s‖ ^ p)]
      intro x _ y _ hxy
      exact hinj hxy
    rw [hScard_real, hsum_eq] at hpack
    have hdiv := div_le_div_of_nonneg_right hpack hden_pos.le
    have hLeq :
        ((2 : ℝ) ^ n * (R_N n) ^ p * ((1 - δ / R_N n) ^ p - p / ((k : ℝ) + p))) /
            ((2 : ℝ) ^ n * kp * (R n) ^ p) = L n := by
      dsimp only [L]
      rw [Real.div_rpow (hRN_pos n).le hR_pos.le]
      field_simp [hden_pos.ne', hkp.ne', hR_pos.ne']
    exact hLeq ▸ hdiv
  have hle_U : ∀ᶠ n in atTop,
      (∑ s ∈ A n, ‖WithLp.toLp (ENNReal.ofReal p) (fun j ↦ (s j : ℝ))‖ ^ p) /
        ((2 : ℝ) ^ n * kp * (R n) ^ p) ≤ U n := by
    refine hev.mono fun n hn ↦ ?_
    have hR_gt_δ : δ < R n := by linarith [(h_bounds n).1]
    have hR_pos : 0 < R n := hδpos.trans hR_gt_δ
    have hsub_pos : 0 < R n - δ := sub_pos.mpr hR_gt_δ
    have hden_pos : 0 < (2 : ℝ) ^ n * kp * (R n) ^ p := by positivity
    have hpack := sum_rpow_le_closest_packing hk hp (hA n) (hR n) hR_gt_δ.le
    have hRNk : C * (R_N n) ^ k = (2 : ℝ) ^ n := by
      dsimp only [R_N]
      rw [← Real.rpow_natCast (((2 : ℝ) ^ n / C) ^ (1 / (k : ℝ))) k,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_real.ne', Real.rpow_one,
        mul_div_cancel₀ _ hC.ne']
    have hterm :
        C * (R n - δ) ^ ((k : ℝ) + p) =
          (2 : ℝ) ^ n * ((R n - δ) / R_N n) ^ k * (R n) ^ p * (1 - δ / R n) ^ p := by
      have h1 : (R n - δ) ^ ((k : ℝ) + p) = (R n - δ) ^ k * (R n - δ) ^ p := by
        rw [Real.rpow_add hsub_pos, Real.rpow_natCast]
      have h2 : (R n - δ) / R n = 1 - δ / R n := by field_simp [hR_pos.ne']
      rw [h1, ← h2, Real.div_rpow hsub_pos.le hR_pos.le, div_pow, ← hRNk]
      have hRNk_pos : (R_N n) ^ k ≠ 0 := pow_ne_zero k (hRN_pos n).ne'
      have hRp_pos : (R n) ^ p ≠ 0 := (Real.rpow_pos_of_pos hR_pos p).ne'
      field_simp [hRNk_pos, hRp_pos]
    have hdiv := div_le_div_of_nonneg_right hpack hden_pos.le
    have hUeq :
        ((2 : ℝ) ^ n * (R n) ^ p - (p / ((k : ℝ) + p)) * C * (R n - δ) ^ ((k : ℝ) + p)) /
            ((2 : ℝ) ^ n * kp * (R n) ^ p) = U n := by
      have hmul_assoc : (p / ((k : ℝ) + p)) * C * (R n - δ) ^ ((k : ℝ) + p) =
          (p / ((k : ℝ) + p)) * (C * (R n - δ) ^ ((k : ℝ) + p)) := by ring
      rw [hmul_assoc, hterm]
      dsimp only [U]
      field_simp [hden_pos.ne', hkp.ne', hR_pos.ne']
    exact hUeq ▸ hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto hU_tendsto hle_L hle_U

end Papers.arxiv_2510_06032

