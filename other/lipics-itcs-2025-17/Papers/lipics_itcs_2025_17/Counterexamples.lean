module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Random Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.lipics_itcs_2025_17.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

Formalizes sharp counterexamples explaining the exact signed/threshold repairs made in the main
formalization of `lipics-itcs-2025-17`, together with concrete non-vacuity witnesses on the
intended `[0, 1]`-valued low-degree polynomial domain:

* `lemma20_signed_counterexample`: refutes the unsigned `p(ρ_j) ≥ a₁ / (2(k+1))` literal claim
  (`paper.md:398`) using `p(X) = -100 + X`.
* `lemma21_signed_counterexample`: refutes the unsigned noise lower bound (`paper.md:414`) using
  `f(x) = x₀` at `x₀ = false` (where `f(x₀) = 1` is the global maximum, so `f(z) - f(x₀) ≤ 0` and
  `noiseOp ρ f x₀ - f x₀ < 0` for all `ρ ∈ [-1/2, 1/2]`).
* `theorem28_var_threshold_counterexample`: refutes using `θ = Var[f]² / (d^C C^k)` in place of
  `θ = μ² / (d^C C^k)` (`paper.md:679`), for EVERY `C ≥ 2` and `k, d ≥ 1`.
* `parity_nonvacuity_witness`: explicit `[0, 1]`-valued polynomial `g ∈ lowDegree ℝ (Fin 2) 4` with
  `1 / 4 ≤ Var[g]` satisfying all hypotheses of Theorems 1/29, 5/30, and Corollary (`paper.md:62`).
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset Polynomial
open scoped BigOperators

public section

/-- **Refutation of unsigned Lemma 20 (`paper.md:398`)**: `p(X) = -100 + X` has degree `1` and
linear coefficient `a₁ = 1`, yet `p(ρ) < a₁ / (2 (k + 1))` for every `ρ ∈ [-1 / 2, 1 / 2]` and
every `k : ℕ`. -/
public theorem lemma20_signed_counterexample :
    ∃ p : ℝ[X], p.natDegree ≤ 1 ∧ p.coeff 1 = 1 ∧
      ∀ (k : ℕ) (ρ : Fin (k + 1) → ℝ),
        (∀ j, ρ j ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) →
        ∀ j, p.eval (ρ j) < p.coeff 1 / (2 * ((k : ℝ) + 1)) := by
  let p : ℝ[X] := Polynomial.C (-100 : ℝ) + Polynomial.X
  refine ⟨p, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  · simp [p]
  · intro k ρ hρ j
    have hj := (hρ j).2
    have hcoeff : p.coeff 1 = 1 := by simp [p]
    have heval : p.eval (ρ j) = -100 + ρ j := by simp [p]
    have hrhs : 0 < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    rw [hcoeff, heval]
    linarith

/-- **Refutation of unsigned Lemma 21 (`paper.md:414`)**: `f(x) = signVal (x 0)` has degree `1`,
and at `x₀ = fun _ => false` (where its linear part `ℓ(x₀) = 1 > 0`), `f` attains its global
maximum `1`, so `f(z) - f(x₀) ≤ 0` everywhere and `noiseOp ρ f x₀ - f x₀ < 0` for all
`ρ ∈ [-1 / 2, 1 / 2]`. -/
public theorem lemma21_signed_counterexample :
    ∃ (f : (Fin 1 → Bool) → ℝ) (x₀ : Fin 1 → Bool),
      f ∈ lowDegree ℝ (Fin 1) 1 ∧
      fourierCoeff f {0} * chi ℝ {0} x₀ = 1 ∧
      (∀ z, f z - f x₀ ≤ 0) ∧
      (∀ ρ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), noiseOp ρ f x₀ - f x₀ < 0) := by
  let f : (Fin 1 → Bool) → ℝ := fun x => signVal (x 0)
  let x₀ : Fin 1 → Bool := fun _ => false
  refine ⟨f, x₀, ?_, ?_, ?_, ?_⟩
  · have hEq : f = chi ℝ {0} := funext fun x => by simp [f, chi_singleton]
    rw [hEq]
    exact chi_mem_lowDegree {0}
  · have hEq : f = chi ℝ {0} := funext fun x => by simp [f, chi_singleton]
    rw [hEq, fourierCoeff_chi]
    simp [x₀, chi_singleton, signVal_false]
  · intro z
    cases hz : z 0 <;> simp [f, x₀, hz, signVal_false, signVal_true]
  · intro ρ hρ
    have hEq : f = chi ℝ {0} := funext fun x => by simp [f, chi_singleton]
    rw [hEq, noiseOp_eq_sum]
    have hsum : ∑ S : Finset (Fin 1), ρ ^ #S * fourierCoeff (chi ℝ {0}) S * chi ℝ S x₀ = ρ := by
      rw [Finset.sum_eq_single {0}]
      · rw [fourierCoeff_chi]
        simp [x₀, chi_singleton, signVal_false]
      · intro S _ hS
        rw [fourierCoeff_chi]
        simp [hS.symm]
      · simp
    rw [hsum]
    have hx : chi ℝ {0} x₀ = 1 := by simp [x₀, chi_singleton, signVal_false]
    rw [hx]
    linarith [hρ.2]

/-- **Refutation of literal Theorem 28 with `θ = Var[f]² / (d^C C^k)` (`paper.md:679`)**:
for every `C ≥ 2` and `k, d ≥ 1`, there exist a finite coordinate type `Fin (m + 1)` and a
`[0, 1]`-valued degree-`1` polynomial `f` (`f ∈ lowDegree ℝ (Fin (m + 1)) d`) whose Fourier weight
outside `J = {j | Var[f]² / (d^C C^k) ≤ Inf_j[f]}` is positive (`μ := 1 / (32 m)`), yet its
Fourier weight above degree `k` vanishes identically (`0 < μ / (d^C C^k)`). -/
public theorem theorem28_var_threshold_counterexample (C k d : ℕ)
    (hC : 2 ≤ C) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∃ (m : ℕ) (f : (Fin (m + 1) → Bool) → ℝ) (μ : ℝ),
      f ∈ lowDegree ℝ (Fin (m + 1)) d ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < μ ∧
      let V : ℝ := 𝔼 x, (f x - 𝔼 z, f z) ^ 2
      let θVar : ℝ := V ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k)
      let J : Finset (Fin (m + 1)) := Finset.univ.filter fun j => θVar ≤ influence j f
      μ ≤ (∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2) ∧
      (∑ S with k < #S, fourierCoeff f S ^ 2) < μ / ((d : ℝ) ^ C * (C : ℝ) ^ k) := by
  set M : ℝ := (d : ℝ) ^ C * (C : ℝ) ^ k
  have hM_ge2 : (2 : ℝ) ≤ M := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ C := one_le_pow₀ (by exact_mod_cast hd)
    have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hC1 : (C : ℝ) ≤ (C : ℝ) ^ k := le_self_pow₀ (by linarith) (by omega)
    nlinarith
  set m : ℕ := Nat.ceil (16 * M) + 2
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hm_ge : 16 * M < (m : ℝ) := by
    have h1 : 16 * M ≤ (Nat.ceil (16 * M) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (Nat.ceil (16 * M) : ℝ) + 2 := by dsimp only [m]; push_cast; ring
    linarith
  let α : Fin (m + 1) → ℝ := Fin.cons (1 / 4 : ℝ) fun _ => 1 / (4 * (m : ℝ))
  let f : (Fin (m + 1) → Bool) → ℝ := fun x =>
    1 / 2 + ∑ i : Fin (m + 1), α i * signVal (x i)
  have hf_chi :
      f = (1 / 2 : ℝ) • chi ℝ ∅ + ∑ i : Fin (m + 1), α i • chi ℝ {i} := by
    funext x
    simp only [f, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, chi_empty, mul_one,
      chi_singleton]
  have hf_deg1 : f ∈ lowDegree ℝ (Fin (m + 1)) 1 := by
    rw [hf_chi]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (lowDegree_mono (by simp) (chi_mem_lowDegree ∅))) ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (chi_mem_lowDegree {i})
  have hf_deg : f ∈ lowDegree ℝ (Fin (m + 1)) d := lowDegree_mono hd hf_deg1
  have hf_rng (x : Fin (m + 1) → Bool) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    have hsum_abs : |∑ i : Fin (m + 1), α i * signVal (x i)| ≤ 1 / 2 := by
      calc |∑ i : Fin (m + 1), α i * signVal (x i)|
          ≤ ∑ i : Fin (m + 1), |α i * signVal (x i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (m + 1), |α i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hs : |signVal (x i)| = 1 := by cases x i <;> simp
            rw [abs_mul, hs, mul_one]
        _ = |α 0| + ∑ i : Fin m, |α i.succ| := Fin.sum_univ_succ _
        _ = 1 / 4 + ∑ _i : Fin m, (1 / (4 * (m : ℝ))) := by
            simp only [α, Fin.cons_zero, Fin.cons_succ]
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ = 1 / 4 + (m : ℝ) * (1 / (4 * (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 / 2 := by field_simp [hmR_pos.ne']; ring
    rw [abs_le] at hsum_abs
    exact ⟨by dsimp only [f]; linarith [hsum_abs.1], by dsimp only [f]; linarith [hsum_abs.2]⟩
  have hf_coeff (S : Finset (Fin (m + 1))) :
      fourierCoeff f S =
        if S = ∅ then 1 / 2 else if h : ∃ i, S = {i} then α h.choose else 0 := by
    let g_fn : (Fin (m + 1) → Bool) → ℝ := fun x =>
      (1 / 2 : ℝ) * chi ℝ ∅ x + ∑ i : Fin (m + 1), α i * chi ℝ {i} x
    have hfg : f = g_fn := by
      funext x; simp [f, g_fn, chi_empty, chi_singleton]
    have hadd : fourierCoeff f S =
        fourierCoeff (fun x => (1 / 2 : ℝ) * chi ℝ ∅ x) S +
          fourierCoeff (fun x => ∑ i : Fin (m + 1), α i * chi ℝ {i} x) S := by
      rw [hfg]
      exact fourierCoeff_add _ _ S
    rw [hadd, fourierCoeff_const_mul, fourierCoeff_chi]
    have hsum_eq :
        fourierCoeff (fun x => ∑ i : Fin (m + 1), α i * chi ℝ {i} x) S =
          ∑ i : Fin (m + 1), α i * (if {i} = S then 1 else 0) := by
      simp only [fourierCoeff, Finset.sum_mul, Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm :
          (𝔼 x : Fin (m + 1) → Bool, α i * chi ℝ {i} x * chi ℝ S x) =
            α i * fourierCoeff (chi ℝ {i}) S := by
        simp only [fourierCoeff, mul_assoc, ← Finset.mul_expect]
      rw [hterm, fourierCoeff_chi]
    rw [hsum_eq]
    by_cases hS0 : S = ∅
    · subst hS0
      simp only [↓reduceIte, mul_one]
      have h0 : ∑ i : Fin (m + 1), α i * (if ({i} : Finset (Fin (m + 1))) = ∅ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp
      rw [h0]
      simp
    · have h0S : (∅ : Finset (Fin (m + 1))) ≠ S := Ne.symm hS0
      simp only [hS0, h0S, ↓reduceIte, mul_zero, zero_add]
      by_cases hSing : ∃ i : Fin (m + 1), S = {i}
      · simp only [hSing, ↓reduceDIte]
        have hi0 := hSing.choose_spec
        rw [Finset.sum_eq_single hSing.choose]
        · rw [← hi0]; simp
        · intro j _ hj
          have hne : ({j} : Finset (Fin (m + 1))) ≠ S := fun heq =>
            hj (Finset.singleton_injective (heq.trans hi0))
          have h0' : (if ({j} : Finset (Fin (m + 1))) = S then (1 : ℝ) else 0) = 0 := by
            simp [hne]
          rw [h0', mul_zero]
        · simp
      · simp only [hSing, ↓reduceDIte]
        exact Finset.sum_eq_zero fun i _ => by
          have hne : ({i} : Finset (Fin (m + 1))) ≠ S := fun heq => hSing ⟨i, heq.symm⟩
          simp [hne]
  have hf_sing (i : Fin (m + 1)) : fourierCoeff f {i} = α i := by
    rw [hf_coeff {i}]
    have hne : ({i} : Finset (Fin (m + 1))) ≠ ∅ := Finset.singleton_ne_empty i
    have hex : ∃ j, ({i} : Finset (Fin (m + 1))) = {j} := ⟨i, rfl⟩
    simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
    congr 1
    exact (Finset.singleton_injective hex.choose_spec).symm
  have hinf_eq (i : Fin (m + 1)) : influence i f = α i ^ 2 := by
    rw [influence_eq_sum_fourierCoeff_sq, Finset.sum_eq_single {i}]
    · rw [hf_sing i]
    · intro S hS hSi
      have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
      have hne0 : S ≠ ∅ := Finset.ne_empty_of_mem hiS
      have hnotS : ¬ ∃ j, S = {j} := by
        rintro ⟨j, rfl⟩
        exact hSi (by simp [Finset.mem_singleton.1 hiS])
      rw [hf_coeff S]
      simp [hne0, hnotS]
    · intro hi
      exfalso
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩)
  have hsum_single : ∑ i : Fin (m + 1), α i ^ 2 = 1 / 16 + 1 / (16 * (m : ℝ)) := by
    rw [Fin.sum_univ_succ]
    simp only [α, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmR_pos.ne']
    ring
  have hV_eq : 𝔼 x, (f x - 𝔼 z, f z) ^ 2 = 1 / 16 + 1 / (16 * (m : ℝ)) := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    have hsub : (Finset.univ.image fun i : Fin (m + 1) => ({i} : Finset (Fin (m + 1)))) ⊆
        Finset.univ.filter fun S => S ≠ ∅ := by
      intro S hS
      rcases Finset.mem_image.1 hS with ⟨i, _, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_ne_empty i⟩
    have hsum_eq :
        (∑ S with S ≠ ∅, fourierCoeff f S ^ 2) =
          ∑ S ∈ Finset.univ.image (fun i : Fin (m + 1) => ({i} : Finset (Fin (m + 1)))),
            fourierCoeff f S ^ 2 := by
      refine (Finset.sum_subset hsub fun S hS hSn => ?_).symm
      have hS0 : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      have hnot : ¬∃ i, S = {i} := by
        rintro ⟨i, rfl⟩
        exact hSn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      rw [hf_coeff S]
      simp [hS0, hnot]
    rw [hsum_eq, Finset.sum_image fun i _ j _ hij => Finset.singleton_injective hij]
    simp_rw [hf_sing]
    exact hsum_single
  set μ : ℝ := 1 / (32 * (m : ℝ))
  refine ⟨m, f, μ, hf_deg, hf_rng, by positivity, ?_⟩
  intro V θVar J
  have hV_ge : (1 / 16 : ℝ) ≤ V := by
    have : 0 ≤ 1 / (16 * (m : ℝ)) := by positivity
    dsimp only [V]; rw [hV_eq]; linarith
  have hV_le : V ≤ 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have : 1 / (16 * (m : ℝ)) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    dsimp only [V]; rw [hV_eq]; linarith
  have hJ_eq : J = {0} := by
    ext i
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hi0
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hi0
      subst hj
      have hinf_j : influence j.succ f = (1 / (4 * (m : ℝ))) ^ 2 := by
        rw [hinf_eq]; simp [α]
      have hm2_gt : 16 * M < (m : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        nlinarith
      have hlt : influence j.succ f < θVar := by
        dsimp only [θVar]
        rw [hinf_j]
        calc (1 / (4 * (m : ℝ))) ^ 2 = 1 / (16 * (m : ℝ) ^ 2) := by ring
          _ < 1 / (16 * (16 * M)) := by gcongr
          _ = (1 / 16 : ℝ) ^ 2 / M := by ring
          _ ≤ V ^ 2 / M := by gcongr
      linarith
    · rintro rfl
      rw [hinf_eq]
      simp only [α, Fin.cons_zero]
      have hle : θVar ≤ 1 / 32 := by
        dsimp only [θVar]
        calc V ^ 2 / M ≤ (1 / 4 : ℝ) ^ 2 / 2 := by gcongr
          _ = 1 / 32 := by norm_num
      linarith
  refine ⟨?_, ?_⟩
  · have hsub :
        Finset.univ.image (fun j : Fin m => ({j.succ} : Finset (Fin (m + 1)))) ⊆
          Finset.univ.filter fun S => ¬S ⊆ J := by
      intro S hS
      rcases Finset.mem_image.1 hS with ⟨j, _, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hJ_eq]
      simp [Fin.succ_ne_zero j]
    have hnonneg :
        ∑ j : Fin m, fourierCoeff f {j.succ} ^ 2 ≤
          ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 := by
      calc ∑ j : Fin m, fourierCoeff f {j.succ} ^ 2
          = ∑ S ∈ Finset.univ.image (fun j : Fin m => ({j.succ} : Finset (Fin (m + 1)))),
              fourierCoeff f S ^ 2 := by
            rw [Finset.sum_image fun a _ b _ hab =>
              Fin.succ_injective _ (Finset.singleton_injective hab)]
        _ ≤ ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hsum_succ : ∑ j : Fin m, fourierCoeff f {j.succ} ^ 2 = 1 / (16 * (m : ℝ)) := by
      simp_rw [hf_sing]
      simp only [α, Fin.cons_succ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hmR_pos.ne']
      ring
    have hdouble : 1 / (16 * (m : ℝ)) = 2 * (1 / (32 * (m : ℝ))) := by ring
    have hpos32 : (0 : ℝ) < 1 / (32 * (m : ℝ)) := by positivity
    have hμ_le : μ ≤ 1 / (16 * (m : ℝ)) := by
      dsimp only [μ]; linarith
    linarith
  · have htail0 : ∑ S with k < #S, fourierCoeff f S ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSk : 1 < #S := lt_of_le_of_lt hk (Finset.mem_filter.1 hS).2
      have hne0 : S ≠ ∅ := (Finset.card_pos.1 (by omega : 0 < #S)).ne_empty
      have hnot : ¬∃ i, S = {i} := by
        rintro ⟨i, rfl⟩
        simp at hSk
      rw [hf_coeff S]
      simp [hne0, hnot]
    rw [htail0]
    exact div_pos (by positivity) (by linarith)

/-- **Intended-domain non-vacuity witness**: the parity indicator
`g(x) = (1 + x₀ x₁) / 2` on `Fin 2 → Bool` has degree at most `4` (`d ≥ 2`), maps into `[0, 1]`,
and satisfies `1 / 4 ≤ Var[g]` (`= 1 / 4`), witnesses all hypotheses of
`theorem29_random_restriction_junta`, `theorem30_random_restriction_influence`, and
`corollary_one_eps_sensitive_fraction`. -/
public theorem parity_nonvacuity_witness :
    let g : (Fin 2 → Bool) → ℝ := fun x => (1 + signVal (x 0) * signVal (x 1)) / 2
    g ∈ lowDegree ℝ (Fin 2) 4 ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      (1 : ℝ) / 4 ≤ 𝔼 x, (g x - 𝔼 z, g z) ^ 2 := by
  intro g
  have hg_chi : g = (1 / 2 : ℝ) • chi ℝ ∅ + (1 / 2 : ℝ) • chi ℝ ({0, 1} : Finset (Fin 2)) := by
    funext x
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, chi_empty, mul_one]
    have h01 : ({0, 1} : Finset (Fin 2)) = insert 0 {1} := rfl
    have hne : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hc : chi ℝ ({0, 1} : Finset (Fin 2)) x = signVal (x 0) * signVal (x 1) := by
      rw [h01, chi_eq_prod_signVal, Finset.prod_insert hne, Finset.prod_singleton]
    rw [hc]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hg_chi]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (lowDegree_mono (by simp) (chi_mem_lowDegree ∅))) ?_
    exact Submodule.smul_mem _ _ (lowDegree_mono (by decide : #({0, 1} : Finset (Fin 2)) ≤ 4)
      (chi_mem_lowDegree {0, 1}))
  · intro x
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [g, h0, h1, signVal_false, signVal_true]
  · have hvar : 𝔼 x, (g x - 𝔼 z, g z) ^ 2 = 1 / 4 := by
      have hg_fn : g = fun x => (1 / 2 : ℝ) * chi ℝ ∅ x +
          (1 / 2 : ℝ) * chi ℝ ({0, 1} : Finset (Fin 2)) x := by
        funext x; simp [hg_chi]
      have hf_coeff (S : Finset (Fin 2)) :
          fourierCoeff g S =
            (1 / 2 : ℝ) * (if ∅ = S then 1 else 0) +
              (1 / 2 : ℝ) * (if ({0, 1} : Finset (Fin 2)) = S then 1 else 0) := by
        rw [hg_fn, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul,
          fourierCoeff_chi, fourierCoeff_chi]
      rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
      simp_rw [hf_coeff]
      rw [Finset.sum_eq_single ({0, 1} : Finset (Fin 2))]
      · have hne0 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
        simp [hne0]; norm_num
      · intro S hS hne
        have hS0 : S ≠ ∅ := (Finset.mem_filter.1 hS).2
        simp [hS0.symm, hne.symm]
      · simp
    rw [hvar]

end

end Papers.lipics_itcs_2025_17
