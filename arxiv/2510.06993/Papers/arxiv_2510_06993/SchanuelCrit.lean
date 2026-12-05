module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Mirjanić, Daattavya Aggarwal,
   Challenger Mishra, "A remark on weighted average multiplicities in prime factorisation",
   arXiv:2510.06993, https://arxiv.org/abs/2510.06993. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06993.Defs
public import Papers.arxiv_2510_06993.CriticalAbscissa
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel

import PaperLib.Analysis.DirichletGroup.Ergodic
import PaperLib.NumberTheory.Transcendental.ElementaryValues
import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Topology.Sequences
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Schanuel Conjecture Deduction and Iterated-Logarithm Phase Counterexample

This module formalizes the Schanuel-conditional linear independence deduction for iterated prime
logarithms and the compiling counterexample to the unguarded $\log p$ vs. $\log\log p$ limit step
in Section 4.3 (`4_Numerical.tex`, lines 144–146 & 196–229) of Viktor Mirjanić, Daattavya Aggarwal,
and Challenger Mishra, *A remark on weighted average multiplicities in prime factorisation*
(`arXiv:2510.06993`):

1. **Schanuel implication**: assuming `Complex.SchanuelConjecture`, the combined family
   $\{\log p\}_{p \mid n} \sqcup \{\log\log p\}_{p \mid n}$ (and hence $\{\log\log p\}_{p \mid n}$)
   is linearly independent over $\mathbb{Q}$.
2. **Erratum 3 counterexamples (`4_Numerical.tex:144, 196-229`)**: for `n = 60`
   (`60 = 2^2 * 3 * 5`), `a = 1`, and `θ = 0`, unconditionally there exists a sequence `b : ℕ → ℝ`
   that `exp (I * b t * log p) → 1` for all `p ∣ 60`, while `natWamDenom 60 (1 + I * b t)`
   converges to a limit strictly different from $\sum_{p \mid 60} \log p$ (and under
   `Complex.SchanuelConjecture`, to the exact limit $-\log 2 + \log 3 + \log 5$).

## Main declarations

* `Papers.arxiv_2510_06993.linearIndependent_log_and_log_log_of_schanuelConjecture`: conditional
  $\mathbb{Q}$-linear independence of $\{\log p\}_{p \mid n} \sqcup \{\log\log p\}_{p \mid n}$.
* `Papers.arxiv_2510_06993.linearIndependent_log_log_of_schanuelConjecture`: conditional
  $\mathbb{Q}$-linear independence of $\{\log\log p\}_{p \mid n}$.
* `Papers.arxiv_2510_06993.erratum3_log_vs_loglog_counterexample`: unconditional counterexample
  at `n = 60` under standard Lean axioms.
* `Papers.arxiv_2510_06993.erratum3_log_vs_loglog_counterexample_of_schanuel`: sharp
  Schanuel-conditional counterexample at `n = 60`.

## Source correspondence & errata

* `4_Numerical.tex` lines 144 & 196–229: the claimed Kronecker limit
  $\lim_t f(a + i b_t) = \sum (\log p_k)^a e^{i \theta_k}$ from $b_t \log p_k \bmod 2\pi \to
  \theta_k$ confuses $(\log p_k)^{i b_t} = e^{i b_t \log\log p_k}$ with $e^{i b_t \log p_k}$; see
  `erratum3_log_vs_loglog_counterexample` and `erratum3_log_vs_loglog_counterexample_of_schanuel`.
-/

public section

noncomputable section

open Complex Filter Finset Metric Topology
open scoped Cardinal

namespace Papers.arxiv_2510_06993

/-! ### Private Helpers -/

private lemma clear_rat_denominators' {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (D : ℕ) (m : ι → ℤ), 0 < D ∧ ∀ i, (m i : ℚ) = (D : ℚ) * q i := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let D : ℕ := ∏ i : ι, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  refine ⟨D, fun i ↦ (q i).num * ((D / (q i).den : ℕ) : ℤ), hD_pos, fun i ↦ ?_⟩
  have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i)
  have hD_eq : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hden : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
  calc (((q i).num * ((D / (q i).den : ℕ) : ℤ) : ℤ) : ℚ)
      = ((q i).num : ℚ) * ((D / (q i).den : ℕ) : ℚ) := by push_cast; rfl
    _ = (D : ℚ) * (((q i).num : ℚ) / ((q i).den : ℚ)) := by
        field_simp [hden]; linear_combination ((q i).num : ℚ) * hD_eq
    _ = (D : ℚ) * q i := by rw [(q i).num_div_den]

private lemma linearIndependent_rat_const_mul' {ι : Type*} {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (fun i ↦ c * s i) := by
  let f : ℝ →ₗ[ℚ] ℝ :=
    { toFun := (c * ·)
      map_add' := mul_add c
      map_smul' := fun q x ↦ by simp [Rat.smul_def]; ring }
  exact hs.map' f (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))

private lemma log_prime_pos'' {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma cpow_log_prime_eq' {p : ℕ} (hp : p.Prime) (a b : ℝ) :
    ((Real.log (p : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) =
      ((Real.log (p : ℝ) ^ a : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b * Real.log (Real.log (p : ℝ)) : ℝ) : ℂ)) := by
  have hpos : 0 < Real.log (p : ℝ) := log_prime_pos'' hp
  have hcne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hcne, Real.rpow_def_of_pos hpos, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.ofReal_log hpos.le]
  congr 1; push_cast; ring

private lemma kroneckerTorusMap_sub' {ι : Type*} (s : ι → ℝ) (u v : ℝ) :
    DirichletGroup.kroneckerTorusMap s (u - v) =
      DirichletGroup.kroneckerTorusMap s u * (DirichletGroup.kroneckerTorusMap s v)⁻¹ := by
  ext j
  simp only [Pi.mul_apply, Pi.inv_apply, DirichletGroup.kroneckerTorusMap_apply, Circle.coe_mul,
    Circle.coe_inv, Circle.coe_exp]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma exists_large_kronecker' {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) (y : ι → Circle) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ b : ℝ, B ≤ b ∧ ∀ i : ι,
      ‖((DirichletGroup.kroneckerTorusMap s b i : Circle) : ℂ) - (y i : ℂ)‖ < ε := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : Set (ι → Circle) := ⋂ i : ι, {x | ‖(x i : ℂ) - (y i : ℂ)‖ < ε / 2}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).norm
      continuous_const
  have hyU : U.Nonempty := ⟨y, Set.mem_iInter.mpr fun i ↦ by simpa using half_pos hε⟩
  have hdir := DirichletGroup.isDirichletMap_kroneckerTorusMap hs
  obtain ⟨t₀, ht₀⟩ := hdir.denseRange_map.exists_mem_open hU_open hyU
  rw [Set.mem_iInter] at ht₀
  set R : ℝ := max 1 (B - t₀)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let f : ℕ → (ι → Circle) := fun k ↦ DirichletGroup.kroneckerTorusMap s ((k : ℝ) * R)
  obtain ⟨_, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq f
  have hdiff_lim : Tendsto (fun m ↦ f (φ (m + 1)) * (f (φ m))⁻¹) atTop (𝓝 1) := by
    simpa [mul_inv_cancel] using (hφ_lim.comp (tendsto_add_atTop_nat 1)).mul hφ_lim.inv
  have hcoord : ∀ i : ι, Tendsto (fun m ↦
      ‖((DirichletGroup.kroneckerTorusMap s (((φ (m + 1) - φ m : ℕ) : ℝ) * R) i : Circle) : ℂ) -
        1‖) atTop (𝓝 0) := fun i ↦ by
    have h1 := (tendsto_pi_nhds.mp hdiff_lim) i
    have hci : Tendsto (fun m ↦ ((f (φ (m + 1)) i * (f (φ m) i)⁻¹ : Circle) : ℂ)) atTop (𝓝 1) :=
      continuous_subtype_val.continuousAt.tendsto.comp h1
    have hsub := (hci.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    simp only [sub_self, norm_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    have hcast : (((φ (m + 1) - φ m : ℕ) : ℝ) * R) = (φ (m + 1) : ℝ) * R - (φ m : ℝ) * R := by
      rw [Nat.cast_sub (hφ_mono (Nat.lt_succ_self m)).le, sub_mul]
    rw [hcast, kroneckerTorusMap_sub']; rfl
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr fun i ↦
    (hcoord i).eventually (eventually_lt_nhds (half_pos hε))).exists
  set d : ℝ := ((φ (m + 1) - φ m : ℕ) : ℝ) * R
  have hd_ge : R ≤ d := by
    have h1 : (1 : ℝ) ≤ ((φ (m + 1) - φ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hφ_mono (Nat.lt_succ_self m))
    simpa [d] using mul_le_mul_of_nonneg_right h1 hR_pos.le
  refine ⟨t₀ + d, by linarith [le_max_right 1 (B - t₀)], fun i ↦ ?_⟩
  have hmul : ((DirichletGroup.kroneckerTorusMap s (t₀ + d) i : Circle) : ℂ) =
      ((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) *
        ((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) := by
    rw [DirichletGroup.kroneckerTorusMap_add]; rfl
  rw [hmul]
  calc ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) *
          ((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - (y i : ℂ)‖
      = ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) *
          (((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - 1) +
          (((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) - (y i : ℂ))‖ := by
          congr 1; ring
    _ ≤ ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ)‖ *
          ‖((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - 1‖ +
          ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) - (y i : ℂ)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
    _ = 1 * ‖((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - 1‖ +
          ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) - (y i : ℂ)‖ := by
          rw [Circle.norm_coe]
    _ < 1 * (ε / 2) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left (hm i) zero_lt_one) (ht₀ i)
    _ = ε := by ring

private lemma exists_kronecker_seq {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) (y : ι → Circle) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧ ∀ i : ι,
      Tendsto (fun t ↦ Complex.exp (Complex.I * ((b t : ℂ) * (s i : ℝ)))) atTop (𝓝 (y i : ℂ)) := by
  have hs' : LinearIndependent ℚ (fun i ↦ (-1 : ℝ) * s i) :=
    linearIndependent_rat_const_mul' hs (c := -1) (by norm_num)
  have hstep : ∀ t : ℕ, ∃ b : ℝ, (t : ℝ) ≤ b ∧ ∀ i : ι,
      ‖((DirichletGroup.kroneckerTorusMap (fun i ↦ (-1 : ℝ) * s i) b i : Circle) : ℂ) -
        (y i : ℂ)‖ < 1 / ((t : ℝ) + 1) :=
    fun t ↦ exists_large_kronecker' hs' y (by positivity) (t : ℝ)
  choose b hb_ge hb using hstep
  refine ⟨b, tendsto_atTop_atTop.mpr fun B ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge B
    exact ⟨N, fun t ht ↦ hN.trans ((Nat.cast_le.mpr ht).trans (hb_ge t))⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun t ht ↦ ?_⟩
    have h1 : Complex.exp (Complex.I * ((b t : ℂ) * (s i : ℝ))) =
        ((DirichletGroup.kroneckerTorusMap (fun j ↦ (-1 : ℝ) * s j) (b t) i : Circle) : ℂ) := by
      rw [DirichletGroup.kroneckerTorusMap_apply, Circle.coe_exp]; congr 1; push_cast; ring
    have hle : (1 : ℝ) / ((t : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ht 1)).trans_lt hN
    rw [h1, dist_eq_norm]
    exact (hb t i).trans hle

/-! ### 1. Schanuel Conjecture Deduction -/

private lemma trdeg_le_of_le_algebraicClosure' {K L : IntermediateField ℚ ℂ}
    (h : K ≤ (algebraicClosure L ℂ).restrictScalars ℚ) :
    Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L := by
  let M : IntermediateField ℚ ℂ := (algebraicClosure L ℂ).restrictScalars ℚ
  have hML : Algebra.trdeg ℚ M = Algebra.trdeg ℚ L := by
    change Algebra.trdeg ℚ (algebraicClosure L ℂ) = Algebra.trdeg ℚ L
    rw [← trdeg_add_eq ℚ L (A := algebraicClosure L ℂ),
      trdeg_eq_zero (R := L) (A := algebraicClosure L ℂ), add_zero]
  exact (trdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective).trans_eq hML

private lemma trdeg_adjoin_le_cardinalMk' (S : Set ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) ≤ #S := by
  let K := IntermediateField.adjoin ℚ S
  let S' : Set K := Set.range fun x : S ↦ (⟨x.1, IntermediateField.subset_adjoin ℚ S x.2⟩ : K)
  let K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ S'
  have hK₀ : K₀ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have hKL : K ≤ K₀.map K.val := IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      ⟨⟨x, IntermediateField.subset_adjoin ℚ S hx⟩,
        IntermediateField.subset_adjoin ℚ S' ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    rcases hKL z.2 with ⟨w, hw, hw_eq⟩; exact Subtype.val_injective hw_eq ▸ hw
  have : Algebra.IsAlgebraic K₀ K :=
    ⟨fun z ↦ isAlgebraic_algebraMap (⟨z, hK₀ ▸ IntermediateField.mem_top⟩ : K₀)⟩
  have htr : Algebra.trdeg (Algebra.adjoin ℚ S') K = 0 := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (R := Algebra.adjoin ℚ S') (S := K₀) (A := K)]
    exact trdeg_eq_zero
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ S') K := trdeg_eq_zero_iff.mp htr
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ S').trans Cardinal.mk_range_le

/-- Under `Complex.SchanuelConjecture`, the family $\{\log p\}_{p \mid n} \sqcup
\{\log \log p\}_{p \mid n}$ is linearly independent over $\mathbb{Q}$. -/
theorem linearIndependent_log_and_log_log_of_schanuelConjecture
    (hSc : Complex.SchanuelConjecture) (n : ℕ) :
    LinearIndependent ℚ
      (Sum.elim (fun p : n.primeFactors ↦ Real.log (p.1 : ℝ))
        (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ)))) := by
  by_cases hne : IsEmpty n.primeFactors
  · exact linearIndependent_empty_type
  rw [not_isEmpty_iff] at hne
  let z : n.primeFactors → ℂ := fun p ↦ (Real.log (p.1 : ℝ) : ℂ)
  let w : n.primeFactors → ℂ := fun p ↦ (Real.log (Real.log (p.1 : ℝ)) : ℂ)
  have hzR : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (p.1 : ℝ)) :=
    Real.linearIndependent_rat_log_of_prime (fun p ↦ Nat.prime_of_mem_primeFactors p.2)
      Subtype.val_injective
  have hzC : LinearIndependent ℚ z :=
    hzR.map' (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
  by_contra hnot
  obtain ⟨g, hg_sum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : n.primeFactors, g (Sum.inr p₀) ≠ 0 := by
    by_contra hd0; push Not at hd0
    have hc0 := Fintype.linearIndependent_iff.mp hzR (fun p ↦ g (Sum.inl p))
      (by simpa [Fintype.sum_sum_type, hd0] using hg_sum)
    cases j₀ with
    | inl p => exact hj₀ (hc0 p)
    | inr p => exact hj₀ (hd0 p)
  obtain ⟨D, mg, hD_pos, hmg_cast⟩ := clear_rat_denominators' g
  let m : n.primeFactors → ℤ := fun p ↦ mg (Sum.inl p)
  let k : n.primeFactors → ℤ := fun p ↦ mg (Sum.inr p)
  have hk₀_ne : k p₀ ≠ 0 := fun h0 ↦ hp₀ <|
    ((mul_eq_zero.mp (by rw [← hmg_cast (Sum.inr p₀), show mg (Sum.inr p₀) = 0 from h0,
      Int.cast_zero] : (D : ℚ) * g (Sum.inr p₀) = 0)).resolve_left
        (Nat.cast_ne_zero.mpr hD_pos.ne'))
  have hsum_int : ∑ p : n.primeFactors, (m p : ℝ) * Real.log (p.1 : ℝ) +
      ∑ p : n.primeFactors, (k p : ℝ) * Real.log (Real.log (p.1 : ℝ)) = 0 := by
    have hD_mul : (D : ℝ) * ∑ j, g j • Sum.elim (fun p : n.primeFactors ↦ Real.log (p.1 : ℝ))
        (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))) j = 0 := by rw [hg_sum, mul_zero]
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum] at hD_mul
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
      (Finset.sum_congr rfl fun p _ ↦ ?_)).symm.trans hD_mul
    · rw [Sum.elim_inl, Rat.smul_def, ← mul_assoc]; congr 1
      exact_mod_cast (hmg_cast (Sum.inl p)).symm
    · rw [Sum.elim_inr, Rat.smul_def, ← mul_assoc]; congr 1
      exact_mod_cast (hmg_cast (Sum.inr p)).symm
  have hprod_oneC : (∏ p : n.primeFactors, (p.1 : ℂ) ^ (m p)) *
      (∏ p : n.primeFactors, (z p) ^ (k p)) = 1 := by
    have h1 : Real.exp (∑ p : n.primeFactors, (m p : ℝ) * Real.log (p.1 : ℝ) +
        ∑ p : n.primeFactors, (k p : ℝ) * Real.log (Real.log (p.1 : ℝ))) = 1 := by
      rw [hsum_int, Real.exp_zero]
    rw [Real.exp_add, Real.exp_sum, Real.exp_sum] at h1
    have hR : (∏ p : n.primeFactors, (p.1 : ℝ) ^ (m p)) *
        (∏ p : n.primeFactors, (Real.log (p.1 : ℝ)) ^ (k p)) = 1 := by
      refine (congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ ↦ ?_)
        (Finset.prod_congr rfl fun p _ ↦ ?_)).symm.trans h1
      · rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr
          (Nat.prime_of_mem_primeFactors p.2).pos), Real.rpow_intCast]
      · rw [mul_comm, ← Real.rpow_def_of_pos (log_prime_pos''
          (Nat.prime_of_mem_primeFactors p.2)), Real.rpow_intCast]
    have hc := congrArg (Complex.ofReal : ℝ → ℂ) hR
    simpa [z, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_zpow] using hc
  let A : Submodule ℚ ℂ := Submodule.span ℚ (Set.range z ∪ Set.range w)
  have hzA : ∀ p, z p ∈ A := fun p ↦ Submodule.subset_span (Or.inl ⟨p, rfl⟩)
  have hwA : ∀ p, w p ∈ A := fun p ↦ Submodule.subset_span (Or.inr ⟨p, rfl⟩)
  let zA : n.primeFactors → A := fun p ↦ ⟨z p, hzA p⟩
  let wA : n.primeFactors → A := fun p ↦ ⟨w p, hwA p⟩
  have hzA_li : LinearIndependent ℚ zA := LinearIndependent.of_comp A.subtype hzC
  let sA : Set A := Set.range zA
  let tA : Set A := Set.range zA ∪ Set.range wA
  have htA_span : ⊤ ≤ Submodule.span ℚ tA := fun x _ ↦ by
    have hsp : (Submodule.span ℚ tA).map A.subtype = A := by
      rw [Submodule.map_span]
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2)
        (Submodule.span_le.mpr fun c hc ↦ ?_)
      rcases hc with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Submodule.subset_span ⟨zA p, Or.inl ⟨p, rfl⟩, rfl⟩
      · exact Submodule.subset_span ⟨wA p, Or.inr ⟨p, rfl⟩, rfl⟩
    have hx : (x : ℂ) ∈ (Submodule.span ℚ tA).map A.subtype := by rw [hsp]; exact x.2
    rcases hx with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
  have hsA_li : LinearIndepOn ℚ id sA := hzA_li.linearIndepOn_id
  have hst : sA ⊆ tA := Set.subset_union_left
  let B := Module.Basis.extendLe hsA_li hst htA_span
  let E := hsA_li.extend hst
  have : Module.Finite ℚ A := Module.Finite.iff_fg.mpr
    (Submodule.fg_span ((Set.finite_range z).union (Set.finite_range w)))
  have hE_fin : Finite E := Module.Finite.finite_basis B
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  let d : ℕ := Fintype.card E
  let e : E ≃ Fin d := Fintype.equivFin E
  let b : Fin d → ℂ := fun i ↦ ((B (e.symm i) : A) : ℂ)
  have hb_li : LinearIndependent ℚ b :=
    (B.linearIndependent.map' A.subtype A.ker_subtype).comp e.symm e.symm.injective
  let x₀ : E := ⟨zA p₀, hsA_li.subset_extend hst ⟨p₀, rfl⟩⟩
  let G : Set ℂ := Set.range (fun x : {y : E // y ≠ x₀} ↦ ((x.1.1 : A) : ℂ))
  have hG_card : #G ≤ ((d - 1 : ℕ) : Cardinal) := by
    have hcard : Fintype.card {y : E // y ≠ x₀} = d - 1 :=
      (Fintype.card_subtype_compl (fun y : E ↦ y = x₀)).trans
        (congrArg (d - ·) (Fintype.card_subtype_eq x₀))
    simpa [Cardinal.mk_fintype, hcard] using (Cardinal.mk_range_le : #G ≤ #{y : E // y ≠ x₀})
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ G
  have hz_mem_G : ∀ p : n.primeFactors, p ≠ p₀ → z p ∈ G := fun p hp ↦
    ⟨⟨⟨zA p, hsA_li.subset_extend hst ⟨p, rfl⟩⟩,
      fun heq ↦ hp (hzC.injective (congrArg (fun u : E ↦ (u.1 : ℂ)) heq))⟩, rfl⟩
  have hz_alg_K : ∀ p : n.primeFactors, IsAlgebraic K (z p) := fun p ↦ by
    by_cases hp : p = p₀
    · subst hp
      have hrem_ne : (∏ q ∈ Finset.univ.erase p, (z q) ^ (k q)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ ↦ zpow_ne_zero _
          (Complex.ofReal_ne_zero.mpr (log_prime_pos'' (Nat.prime_of_mem_primeFactors q.2)).ne')
      have hm_ne : (∏ q : n.primeFactors, (q.1 : ℂ) ^ (m q)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ ↦ zpow_ne_zero _
          (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors q.2).ne_zero)
      have hpow_in : (z p) ^ (k p) ∈ K := by
        have heq : (z p) ^ (k p) = (∏ q : n.primeFactors, (q.1 : ℂ) ^ (m q))⁻¹ *
            (∏ q ∈ Finset.univ.erase p, (z q) ^ (k q))⁻¹ := by
          have hsplit := (Finset.mul_prod_erase Finset.univ (fun q ↦ (z q) ^ (k q))
            (Finset.mem_univ p)).symm
          rw [hsplit] at hprod_oneC
          apply mul_right_cancel₀ hrem_ne
          rw [mul_assoc, inv_mul_cancel₀ hrem_ne, mul_one]
          apply mul_left_cancel₀ hm_ne
          rw [mul_inv_cancel₀ hm_ne]
          exact hprod_oneC
        rw [heq]
        exact K.mul_mem (K.inv_mem (K.prod_mem fun q _ ↦ zpow_mem (K.natCast_mem q.1) _))
          (K.inv_mem (K.prod_mem fun q hq ↦ zpow_mem
            (IntermediateField.subset_adjoin ℚ G (hz_mem_G q (Finset.mem_erase.mp hq).1)) _))
      have hnat_in : (z p) ^ (k p).natAbs ∈ K := by
        rcases le_or_gt 0 (k p) with hge | hlt
        · rw [← zpow_natCast, Int.natAbs_of_nonneg hge]; exact hpow_in
        · rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, zpow_neg]; exact K.inv_mem hpow_in
      exact IsAlgebraic.of_pow (Int.natAbs_pos.mpr hk₀_ne)
        (isAlgebraic_algebraMap (⟨_, hnat_in⟩ : K))
    · exact isAlgebraic_algebraMap (⟨z p, IntermediateField.subset_adjoin ℚ G (hz_mem_G p hp)⟩ : K)
  have hLK : IntermediateField.adjoin ℚ (Set.range b ∪ Set.range (fun i ↦ Complex.exp (b i))) ≤
      (algebraicClosure K ℂ).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change b i ∈ algebraicClosure K ℂ
      rw [mem_algebraicClosure_iff]
      by_cases heq : e.symm i = x₀
      · have hbi : b i = z p₀ := by simp [b, B, zA, heq, x₀, Module.Basis.extendLe_apply_self]
        exact hbi ▸ hz_alg_K p₀
      · have hmem : b i ∈ G :=
          ⟨⟨e.symm i, heq⟩, by simp [b, B, Module.Basis.extendLe_apply_self]⟩
        exact isAlgebraic_algebraMap (⟨b i, IntermediateField.subset_adjoin ℚ G hmem⟩ : K)
    · have hpair : b i ∈ Submodule.span ℚ (Set.range (Sum.elim z w)) := by
        have hrg : Set.range (Sum.elim z w) = Set.range z ∪ Set.range w := by
          ext c; simp
        rw [hrg]; exact (B (e.symm i) : A).2
      obtain ⟨q, hq_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hpair
      obtain ⟨D', m', hD'_pos, hm'_cast⟩ := clear_rat_denominators' q
      have hD'_mul : (D' : ℂ) * b i = ∑ j, (m' j : ℂ) * Sum.elim z w j := by
        rw [← hq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Rat.smul_def, ← mul_assoc]; congr 1; exact_mod_cast (hm'_cast j).symm
      have hexp_pow :
          (Complex.exp (b i)) ^ D' = ∏ j, (Complex.exp (Sum.elim z w j)) ^ (m' j) := by
        rw [← Complex.exp_nat_mul, hD'_mul, Complex.exp_sum]
        exact Finset.prod_congr rfl fun j _ ↦ Complex.exp_int_mul _ _
      refine mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hD'_pos ?_)
      rw [hexp_pow, ← mem_algebraicClosure_iff]
      refine (algebraicClosure K ℂ).prod_mem fun j _ ↦ zpow_mem ?_ _
      rcases j with p | p
      · have hzp : Complex.exp (z p) = (p.1 : ℂ) := by
          simp only [z, ← Complex.ofReal_exp,
            Real.exp_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors p.2).pos),
            Complex.ofReal_natCast]
        rw [Sum.elim_inl, hzp]; exact mem_algebraicClosure_iff.mpr (isAlgebraic_natCast p.1)
      · have hwp : Complex.exp (w p) = z p := by
          simp only [w, z, ← Complex.ofReal_exp,
            Real.exp_log (log_prime_pos'' (Nat.prime_of_mem_primeFactors p.2))]
        rw [Sum.elim_inr, hwp]; exact mem_algebraicClosure_iff.mpr (hz_alg_K p)
  have hd_le : d ≤ d - 1 := Nat.cast_le.mp <|
    ((Complex.schanuelConjecture_iff_trdeg.mp hSc) d b hb_li).trans
      ((trdeg_le_of_le_algebraicClosure' hLK).trans ((trdeg_adjoin_le_cardinalMk' G).trans hG_card))
  have hd_pos : 1 ≤ d := Fintype.card_pos_iff.mpr ⟨x₀⟩
  omega

/-- Under `Complex.SchanuelConjecture`, $\{ \log \log p \}_{p \mid n}$ is linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_log_log_of_schanuelConjecture
    (hSc : Complex.SchanuelConjecture) (n : ℕ) :
    LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))) :=
  (linearIndependent_log_and_log_log_of_schanuelConjecture hSc n).comp Sum.inr Sum.inr_injective

/-! ### 2. Erratum 3 Counterexamples at `n = 60` -/

private lemma prime_five : Nat.Prime 5 := by decide

private lemma sixty_primeFactors_eq : (60 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (60 : ℕ) = 2 ^ 2 * (3 * 5) by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.prime_three.primeFactors, prime_five.primeFactors]
  ext x; simp; tauto

private lemma sixty_factorization_two_ne_three :
    (60 : ℕ).factorization 2 ≠ (60 : ℕ).factorization 3 := by
  rw [show (60 : ℕ) = 2 ^ 2 * (3 * 5) by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_pow]
  simp [Nat.prime_two.factorization, Nat.prime_three.factorization, prime_five.factorization]

private lemma linearIndependent_log_2_3_5_and_loglog_2 :
    LinearIndependent ℚ ![Real.log 2, Real.log 3, Real.log 5, Real.log (Real.log 2)] := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hprimes : LinearIndependent ℚ (fun i : Fin 3 ↦ Real.log ((![2, 3, 5] i : ℕ) : ℝ)) :=
    Real.linearIndependent_rat_log_of_prime
      (fun i ↦ by fin_cases i <;> [exact Nat.prime_two; exact Nat.prime_three; exact prime_five])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  have hq3 : q 3 = 0 := by
    by_contra hne
    obtain ⟨D, m, hD_pos, hm_cast⟩ := clear_rat_denominators' q
    have hm3_ne : m 3 ≠ 0 := fun h0 ↦ hne <|
      ((mul_eq_zero.mp (by rw [← hm_cast 3, h0, Int.cast_zero] : (D : ℚ) * q 3 = 0)).resolve_left
        (Nat.cast_ne_zero.mpr hD_pos.ne'))
    have hsumR : (m 0 : ℝ) * Real.log 2 + (m 1 : ℝ) * Real.log 3 + (m 2 : ℝ) * Real.log 5 +
        (m 3 : ℝ) * Real.log (Real.log 2) = 0 := by
      have hD_mul : (D : ℝ) * (q 0 • Real.log 2 + q 1 • Real.log 3 + q 2 • Real.log 5 +
          q 3 • Real.log (Real.log 2)) = 0 := by
        rw [show q 0 • Real.log 2 + q 1 • Real.log 3 + q 2 • Real.log 5 +
          q 3 • Real.log (Real.log 2) = 0 by
            simpa [Fin.sum_univ_four, add_assoc] using hq, mul_zero]
      have ht : ∀ i : Fin 4, (D : ℝ) * (q i : ℝ) = (m i : ℝ) := fun i ↦ by
        exact_mod_cast (hm_cast i).symm
      simp only [Rat.smul_def] at hD_mul
      rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ht 0, ht 1, ht 2, ht 3] at hD_mul
      exact hD_mul
    have hexp_eq :
        (Real.log 2) ^ (m 3) = (2 : ℝ) ^ (-m 0) * (3 : ℝ) ^ (-m 1) * (5 : ℝ) ^ (-m 2) := by
      have h1 : (m 3 : ℝ) * Real.log (Real.log 2) =
          ((-m 0 : ℤ) : ℝ) * Real.log 2 + ((-m 1 : ℤ) : ℝ) * Real.log 3 +
            ((-m 2 : ℤ) : ℝ) * Real.log 5 := by
        push_cast; linarith
      have h2 := congrArg Real.exp h1
      rw [Real.exp_add, Real.exp_add, mul_comm (m 3 : ℝ),
        ← Real.rpow_def_of_pos (Real.log_pos (by norm_num)), Real.rpow_intCast,
        mul_comm ((-m 0 : ℤ) : ℝ), ← Real.rpow_def_of_pos (by norm_num), Real.rpow_intCast,
        mul_comm ((-m 1 : ℤ) : ℝ), ← Real.rpow_def_of_pos (by norm_num), Real.rpow_intCast,
        mul_comm ((-m 2 : ℤ) : ℝ), ← Real.rpow_def_of_pos (by norm_num), Real.rpow_intCast] at h2
      exact h2
    let r : ℚ := (2 : ℚ) ^ (-m 0) * (3 : ℚ) ^ (-m 1) * (5 : ℚ) ^ (-m 2)
    have hrR : (Real.log 2) ^ (m 3) = (r : ℝ) := by rw [hexp_eq]; dsimp [r]; push_cast; rfl
    have halg : IsAlgebraic ℚ (Real.log 2) := by
      rcases le_or_gt 0 (m 3) with hge | hlt
      · have hkpos : 0 < (m 3).natAbs := Int.natAbs_pos.mpr hm3_ne
        have hpow : (Real.log 2) ^ (m 3).natAbs = (r : ℝ) := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg hge, hrR]
        exact IsAlgebraic.of_pow hkpos (hpow ▸ isAlgebraic_ratCast ℚ r)
      · have hkpos : 0 < (m 3).natAbs := Int.natAbs_pos.mpr hm3_ne
        have hpow : (Real.log 2) ^ (m 3).natAbs = ((r⁻¹ : ℚ) : ℝ) := by
          rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, zpow_neg, hrR, Rat.cast_inv]
        exact IsAlgebraic.of_pow hkpos (hpow ▸ isAlgebraic_ratCast ℚ r⁻¹)
    exact Real.transcendental_rat_log_natCast (by decide : 2 ≤ 2) halg
  have hq012 := Fintype.linearIndependent_iff.mp hprimes ![q 0, q 1, q 2]
    (by rw [Fin.sum_univ_three]; simpa [Fin.sum_univ_four, hq3, add_assoc] using hq)
  intro i; fin_cases i <;> [exact hq012 0; exact hq012 1; exact hq012 2; exact hq3]

private lemma sixty_natWamDenom_one_split (b : ℝ) :
    natWamDenom 60 (1 + Complex.I * (b : ℂ)) =
      (Real.log 2 : ℂ) * Complex.exp (Complex.I * ((b : ℂ) * Real.log (Real.log 2))) +
      (Real.log 3 : ℂ) * Complex.exp (Complex.I * ((b : ℂ) * Real.log (Real.log 3))) +
      (Real.log 5 : ℂ) * Complex.exp (Complex.I * ((b : ℂ) * Real.log (Real.log 5))) := by
  rw [natWamDenom_def, sixty_primeFactors_eq, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm,
    cpow_log_prime_eq' Nat.prime_two 1 b, cpow_log_prime_eq' Nat.prime_three 1 b,
    cpow_log_prime_eq' prime_five 1 b]
  simp only [Nat.cast_ofNat, Real.rpow_one, Complex.ofReal_mul]
  ring

private lemma sixty_sum_exp_zero_eq :
    ∑ p ∈ (60 : ℕ).primeFactors, ((Real.log (p : ℝ) : ℂ) ^ (1 : ℂ)) * Complex.exp 0 =
      ((Real.log 2 + Real.log 3 + Real.log 5 : ℝ) : ℂ) := by
  rw [sixty_primeFactors_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Complex.cpow_one]; ring

/-- **Erratum 3 counterexample (`4_Numerical.tex:144` & `196-229`)**: for `n = 60`
(`60 = 2^2 * 3 * 5`), `a = 1`, and `θ = 0`, unconditionally there exists a sequence `b : ℕ → ℝ`
tending to `+∞` such that `Complex.exp (Complex.I * (b t * Real.log p)) → 1` for every
`natWamDenom 60 (1 + Complex.I * b t)` converges to a limit `L` with
`L.re ≤ -Real.log 2 + Real.log 3 + Real.log 5` and
`L ≠ ∑ p ∈ (60 : ℕ).primeFactors, ((Real.log (p : ℝ) : ℂ) ^ (1 : ℂ)) * Complex.exp 0`. -/
theorem erratum3_log_vs_loglog_counterexample :
    3 ≤ (60 : ℕ).primeFactors.card ∧
      (∃ p ∈ (60 : ℕ).primeFactors, ∃ q ∈ (60 : ℕ).primeFactors,
        (60 : ℕ).factorization p ≠ (60 : ℕ).factorization q) ∧
      ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
        (∀ p ∈ (60 : ℕ).primeFactors,
          Tendsto (fun t ↦ Complex.exp (Complex.I * ((b t : ℂ) * Real.log (p : ℝ)))) atTop (𝓝 1)) ∧
        ∃ L : ℂ, Tendsto (fun t ↦ natWamDenom 60 (1 + Complex.I * (b t : ℂ))) atTop (𝓝 L) ∧
          L.re ≤ -Real.log 2 + Real.log 3 + Real.log 5 ∧
          L ≠ ∑ p ∈ (60 : ℕ).primeFactors,
            ((Real.log (p : ℝ) : ℂ) ^ (1 : ℂ)) * Complex.exp 0 := by
  have h60_card : (60 : ℕ).primeFactors.card = 3 := by rw [sixty_primeFactors_eq]; decide
  refine ⟨by omega, ⟨2, by rw [sixty_primeFactors_eq]; decide, 3,
    by rw [sixty_primeFactors_eq]; decide, sixty_factorization_two_ne_three⟩, ?_⟩
  obtain ⟨b₀, hb₀_top, hb₀_lim⟩ :=
    exists_kronecker_seq linearIndependent_log_2_3_5_and_loglog_2 ![1, 1, 1, -1]
  let c : ℕ → Circle × Circle := fun t ↦
    (Circle.exp (b₀ t * Real.log (Real.log 3)), Circle.exp (b₀ t * Real.log (Real.log 5)))
  obtain ⟨⟨z₃, z₅⟩, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq c
  let b : ℕ → ℝ := b₀ ∘ φ
  refine ⟨b, hb₀_top.comp hφ_mono.tendsto_atTop, ?_, ?_⟩
  · have hcoord (i : Fin 4) :
        Tendsto (fun t ↦ Complex.exp (Complex.I *
          ((b t : ℂ) * ↑(![Real.log 2, Real.log 3, Real.log 5, Real.log (Real.log 2)] i))))
          atTop (𝓝 (↑(![(1 : Circle), 1, 1, -1] i) : ℂ)) :=
      (hb₀_lim i).comp hφ_mono.tendsto_atTop
    intro p hp
    rw [sixty_primeFactors_eq] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa using hcoord 0
    · simpa using hcoord 1
    · simpa using hcoord 2
  · have hl2 : Tendsto (fun t ↦ Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log 2))))
        atTop (𝓝 (-1 : ℂ)) := by
      have h0 : Tendsto (fun t ↦ Complex.exp (Complex.I * ((b₀ t : ℂ) * Real.log (Real.log 2))))
          atTop (𝓝 (-1 : ℂ)) := by simpa using hb₀_lim 3
      exact (h0.comp hφ_mono.tendsto_atTop).congr (fun _ ↦ rfl)
    have hl3 : Tendsto (fun t ↦ Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log 3))))
        atTop (𝓝 (z₃ : ℂ)) := by
      refine (continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hφ_lim)).congr fun t ↦ ?_
      change (Circle.exp (b₀ (φ t) * Real.log (Real.log 3)) : ℂ) = _
      rw [Circle.coe_exp]; simp [b]; congr 1; ring
    have hl5 : Tendsto (fun t ↦ Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log 5))))
        atTop (𝓝 (z₅ : ℂ)) := by
      refine (continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hφ_lim)).congr fun t ↦ ?_
      change (Circle.exp (b₀ (φ t) * Real.log (Real.log 5)) : ℂ) = _
      rw [Circle.coe_exp]; simp [b]; congr 1; ring
    let L : ℂ :=
      (Real.log 2 : ℂ) * (-1) + (Real.log 3 : ℂ) * (z₃ : ℂ) + (Real.log 5 : ℂ) * (z₅ : ℂ)
    have hz3 : (z₃ : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe z₃)
    have hz5 : (z₅ : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe z₅)
    have hre : L.re = -Real.log 2 + Real.log 3 * (z₃ : ℂ).re + Real.log 5 * (z₅ : ℂ).re := by
      simp only [L, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_neg, mul_one]
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hl5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    refine ⟨L, ?_, by rw [hre]; nlinarith, fun hEq ↦ ?_⟩
    · simp_rw [sixty_natWamDenom_one_split]
      exact ((tendsto_const_nhds.mul hl2).add
        (tendsto_const_nhds.mul hl3)).add (tendsto_const_nhds.mul hl5)
    · have hEq_re := congrArg Complex.re (hEq.trans sixty_sum_exp_zero_eq)
      simp only [Complex.ofReal_re] at hEq_re; nlinarith

/-- Conditional under `Complex.SchanuelConjecture`, the Erratum 3 sequence at `n = 60` has the exact
limit `(-Real.log 2 + Real.log 3 + Real.log 5 : ℂ)`. -/
theorem erratum3_log_vs_loglog_counterexample_of_schanuel
    (hSc : Complex.SchanuelConjecture) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
      (∀ p ∈ (60 : ℕ).primeFactors,
        Tendsto (fun t ↦ Complex.exp (Complex.I * ((b t : ℂ) * Real.log (p : ℝ)))) atTop (𝓝 1)) ∧
      Tendsto (fun t ↦ natWamDenom 60 (1 + Complex.I * (b t : ℂ))) atTop
        (𝓝 ((-Real.log 2 + Real.log 3 + Real.log 5 : ℝ) : ℂ)) ∧
      ((-Real.log 2 + Real.log 3 + Real.log 5 : ℝ) : ℂ) ≠
        ∑ p ∈ (60 : ℕ).primeFactors, ((Real.log (p : ℝ) : ℂ) ^ (1 : ℂ)) * Complex.exp 0 := by
  let y : (60 : ℕ).primeFactors ⊕ (60 : ℕ).primeFactors → Circle := fun j ↦
    match j with | Sum.inl _ => 1 | Sum.inr p => if p.1 = 2 then -1 else 1
  obtain ⟨b, hb_top, hb_lim⟩ :=
    exists_kronecker_seq (linearIndependent_log_and_log_log_of_schanuelConjecture hSc 60) y
  refine ⟨b, hb_top, fun p hp ↦ by simpa [y] using hb_lim (Sum.inl ⟨p, hp⟩), ?_, ?_⟩
  · have hl := fun (p : ℕ) (hp : p ∈ (60 : ℕ).primeFactors) ↦ by
      simpa [y] using hb_lim (Sum.inr ⟨p, hp⟩)
    simp_rw [sixty_natWamDenom_one_split]
    have hlim : ((-Real.log 2 + Real.log 3 + Real.log 5 : ℝ) : ℂ) =
        (Real.log 2 : ℂ) * (-1) + (Real.log 3 : ℂ) * 1 + (Real.log 5 : ℂ) * 1 := by
      push_cast; ring
    rw [hlim]
    exact ((tendsto_const_nhds.mul
        (by simpa using hl 2 (by rw [sixty_primeFactors_eq]; decide))).add
      (tendsto_const_nhds.mul
        (by simpa using hl 3 (by rw [sixty_primeFactors_eq]; decide)))).add
      (tendsto_const_nhds.mul (by simpa using hl 5 (by rw [sixty_primeFactors_eq]; decide)))
  · rw [sixty_sum_exp_zero_eq]; intro hEq
    have hre := congrArg Complex.re hEq; simp only [Complex.ofReal_re] at hre
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Papers.arxiv_2510_06993

end
