module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24219.DiscretePartSeparation
public import Papers.arxiv_2510_24219.TrigObstruction

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import PaperLib.Analysis.Fourier.WeightedWienerAlgebra
import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# General Criterion of Rational-Infinite Divisibility for Discrete Distributions

Proves the Alexeev–Khartov / Khartov general discrete rational-infinite divisibility criterion
(`\label{fact_disc}` in `DensenessQ_Arxiv_v2.tex`) under standard Lean axioms: for `F ∈ DFdisc`,
`F ∈ RID ↔ 0 < ⨅ t : ℝ, ‖cdfCharFun F t‖` (equivalently, `∃ c > 0, ∀ t : ℝ, c ≤ ‖cdfCharFun F t‖`).

Necessity follows from `lm_fdsep0` at mixing weight `c_d = 1`. Sufficiency constructs the discrete
convolution Banach algebra `ℓ¹(ℝ, ℂ)` via `DiscreteConvolution.WeightedAddLpOneAlgebra ℝ`, lifts a
finite-support truncation to a multi-periodic torus function via `ℚ`-linearly independent
bases and `le_norm_of_periodic_linearIndependent_diag`, approximates its periodic logarithm by a
finite trigonometric polynomial via Stone–Weierstrass on the quotient torus, shows every Gelfand
character lies in the closure of real Fourier evaluations via
`exists_diag_approx_of_periodic_linearIndependent`, extracts a Banach-algebra logarithm on the
identity component of `ℓ¹(ℝ, ℂ)ˣ`, and realizes the positive and negative jump parts as compound
Poisson laws.

## Source correspondence

- `arXiv:2510.24219v2`, `\label{fact_disc}` (`DensenessQ_Arxiv_v2.tex`): `fact_disc`,
  `mem_RID_iff_exists_pos_le_norm_cdfCharFun_of_mem_DFdisc`.
- `arXiv:2510.24219v2`, Section 4 `ℚ`-basis & common-denominator expansion
  (`DensenessQ_Arxiv_v2.tex`): `exists_rat_indep_int_comb_extending`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_24219

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal ComplexConjugate

/-! ### Part 1: Extending a `ℚ`-linearly independent family with integer combinations -/

private lemma exists_rat_indep_rat_comb_extending {m₀ K : ℕ} {β₀ : Fin m₀ → ℝ}
    (hβ₀ : LinearIndependent ℚ β₀) (u : Fin K → ℝ) :
    ∃ (M : ℕ) (hM : m₀ ≤ M) (γ : Fin M → ℝ) (q : Fin K → Fin M → ℚ),
      LinearIndependent ℚ γ ∧
      (∀ j : Fin m₀, γ ⟨j.1, j.2.trans_le hM⟩ = β₀ j) ∧
      ∀ k : Fin K, u k = ∑ j : Fin M, (q k j : ℝ) * γ j := by
  induction K with
  | zero =>
    exact ⟨m₀, le_rfl, β₀, Fin.elim0, hβ₀, fun _ ↦ rfl, fun k ↦ Fin.elim0 k⟩
  | succ K ih =>
    obtain ⟨M, hM, γ, q, hγ, hγ_ext, hq⟩ := ih (fun k : Fin K ↦ u k.castSucc)
    let y : ℝ := u (Fin.last K)
    by_cases hspan : ∃ c : Fin M → ℚ, y = ∑ j : Fin M, (c j : ℝ) * γ j
    · obtain ⟨c, hc⟩ := hspan
      refine ⟨M, hM, γ, Fin.snoc q c, hγ, hγ_ext, fun k ↦ ?_⟩
      refine k.lastCases ?_ fun k₀ ↦ ?_
      · simp [Fin.snoc_last, y, hc]
      · simp [Fin.snoc_castSucc, hq k₀]
    · let γ' : Fin (M + 1) → ℝ := Fin.snoc γ y
      have hγ' : LinearIndependent ℚ γ' := by
        rw [Fintype.linearIndependent_iff] at hγ ⊢
        intro r hr
        rw [Fin.sum_univ_castSucc] at hr
        simp only [γ', Fin.snoc_castSucc, Fin.snoc_last, Rat.smul_def] at hr
        by_cases hr_last : r (Fin.last M) = 0
        · have hsum0 : ∑ i : Fin M, r i.castSucc • γ i = 0 := by
            simpa [Rat.smul_def, hr_last] using hr
          intro j
          refine j.lastCases hr_last (fun i ↦ hγ (fun k ↦ r k.castSucc) hsum0 i)
        · exfalso
          apply hspan
          have hr_real : (r (Fin.last M) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr_last
          refine ⟨fun i ↦ -r i.castSucc / r (Fin.last M), ?_⟩
          have hsum_eq : ∑ j : Fin M, ((-r j.castSucc / r (Fin.last M) : ℚ) : ℝ) * γ j =
              -(∑ j : Fin M, (r j.castSucc : ℝ) * γ j) / (r (Fin.last M) : ℝ) := by
            rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            push_cast; ring
          rw [hsum_eq, eq_div_iff hr_real]
          linarith
      let q' : Fin (K + 1) → Fin (M + 1) → ℚ :=
        Fin.snoc (fun k₀ ↦ Fin.snoc (q k₀) 0) (fun j ↦ if j = Fin.last M then 1 else 0)
      refine ⟨M + 1, hM.trans (Nat.le_succ M), γ', q', hγ', fun j ↦ ?_, fun k ↦ ?_⟩
      · have hcast : (⟨j.1, j.2.trans_le (hM.trans (Nat.le_succ M))⟩ : Fin (M + 1)) =
            (⟨j.1, j.2.trans_le hM⟩ : Fin M).castSucc := rfl
        dsimp only [γ']
        rw [hcast, Fin.snoc_castSucc, hγ_ext j]
      · refine k.lastCases ?_ fun k₀ ↦ ?_
        · dsimp only [q', γ', y]
          rw [Fin.snoc_last, Finset.sum_eq_single (Fin.last M)]
          · simp [Fin.snoc_last]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [q', Fin.snoc_castSucc]
          rw [Fin.sum_univ_castSucc]
          simp [γ', Fin.snoc_castSucc, Fin.snoc_last, hq k₀]

/-- Given a `ℚ`-linearly independent tuple `β₀ : Fin m₀ → ℝ` and a finite family `u : Fin K → ℝ`,
there exist `M ≥ m₀`, a `ℚ`-linearly independent tuple `β : Fin M → ℝ`, a positive integer `κ > 0`,
and integer coefficients `A : Fin K → Fin M → ℤ` such that `κ * β j = β₀ j` for `j < m₀` and
`u k = ∑ j, A k j * β j` for every `k : Fin K`. -/
theorem exists_rat_indep_int_comb_extending {m₀ K : ℕ} {β₀ : Fin m₀ → ℝ}
    (hβ₀ : LinearIndependent ℚ β₀) (u : Fin K → ℝ) :
    ∃ (M : ℕ) (hM : m₀ ≤ M) (β : Fin M → ℝ) (κ : ℕ) (A : Fin K → Fin M → ℤ),
      0 < κ ∧ LinearIndependent ℚ β ∧
      (∀ j : Fin m₀, (κ : ℝ) * β ⟨j.1, j.2.trans_le hM⟩ = β₀ j) ∧
      ∀ k : Fin K, u k = ∑ j : Fin M, (A k j : ℝ) * β j := by
  obtain ⟨M, hM, γ, q, hγ, hγ_ext, hq⟩ := exists_rat_indep_rat_comb_extending hβ₀ u
  let κ : ℕ := ∏ k : Fin K, ∏ j : Fin M, (q k j).den
  have hκ_pos : 0 < κ := Finset.prod_pos fun k _ ↦ Finset.prod_pos fun j _ ↦ (q k j).den_pos
  have hκ_ne_real : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ_pos.ne'
  have hκ_ne_rat : (κ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hκ_pos.ne'
  let β : Fin M → ℝ := fun j ↦ γ j / (κ : ℝ)
  have hβ_indep : LinearIndependent ℚ β := by
    rw [Fintype.linearIndependent_iff] at hγ ⊢
    intro r hr j
    have hr' : ∑ i : Fin M, (r i / (κ : ℚ)) • γ i = 0 := by
      simp only [Rat.smul_def, β] at hr ⊢
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hr
      push_cast; ring
    have hdiv0 := hγ (fun i ↦ r i / (κ : ℚ)) hr' j
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hκ_ne_rat
  let A : Fin K → Fin M → ℤ := fun k j ↦ (q k j).num * ((κ / (q k j).den : ℕ) : ℤ)
  refine ⟨M, hM, β, κ, A, hκ_pos, hβ_indep, fun j ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [β]
    rw [mul_div_cancel₀ _ hκ_ne_real, hγ_ext j]
  · rw [hq k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdvd : (q k j).den ∣ κ :=
      dvd_trans (Finset.dvd_prod_of_mem (fun i : Fin M ↦ (q k i).den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun r : Fin K ↦ ∏ i : Fin M, (q r i).den) (Finset.mem_univ k))
    have hmul_div : ((q k j).den : ℝ) * ((κ / (q k j).den : ℕ) : ℝ) = (κ : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hden_ne : ((q k j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q k j).den_pos.ne'
    dsimp only [A, β]
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp [hden_ne, hκ_ne_real]
    rw [← hmul_div]
    ring

/-! ### Part 2: Multi-torus winding-logarithm lifting and Stone–Weierstrass approximation -/

private def periodLattice (M : ℕ) : AddSubgroup (Fin M → ℝ) :=
  AddSubgroup.pi univ fun _ : Fin M ↦ AddSubgroup.zmultiples (2 * Real.pi)

private abbrev TorusQuot (M : ℕ) := (Fin M → ℝ) ⧸ periodLattice M

private lemma mem_periodLattice_iff {M : ℕ} {v : Fin M → ℝ} :
    v ∈ periodLattice M ↔ ∀ j : Fin M, ∃ k : ℤ, v j = (k : ℝ) * (2 * Real.pi) := by
  simp only [periodLattice, AddSubgroup.mem_pi, mem_univ, forall_true_left,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, eq_comm]

private def torusEmbed {M : ℕ} (q : TorusQuot M) : Fin M → ℂ :=
  Quotient.liftOn' q (fun θ j ↦ Complex.exp (Complex.I * (θ j : ℂ))) fun a b hab ↦ by
    have hdiff : -a + b ∈ periodLattice M := QuotientAddGroup.leftRel_apply.mp hab
    ext j
    obtain ⟨k, hk⟩ := mem_periodLattice_iff.mp hdiff j
    have hbj : b j = a j + (k : ℝ) * (2 * Real.pi) := by
      have h1 : -a j + b j = (k : ℝ) * (2 * Real.pi) := hk
      linarith
    rw [hbj]
    have hexp : Complex.I * ((a j + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (a j : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma continuous_torusEmbed {M : ℕ} : Continuous (torusEmbed (M := M)) :=
  continuous_coinduced_dom.mpr (by
    change Continuous fun θ : Fin M → ℝ ↦ fun j : Fin M ↦ Complex.exp (Complex.I * (θ j : ℂ))
    fun_prop)

private lemma torusEmbed_injective {M : ℕ} : Function.Injective (torusEmbed (M := M)) := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | _ a => ?_
  induction y using QuotientAddGroup.induction_on with | _ b => ?_
  apply QuotientAddGroup.eq.mpr
  rw [mem_periodLattice_iff]
  intro j
  have hj := congrFun hxy j
  dsimp [torusEmbed] at hj
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hj.symm
  refine ⟨k, ?_⟩
  have h1 : Complex.I * (b j : ℂ) = Complex.I * (a j : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) :=
    hk
  have h2 : ((b j : ℝ) : ℂ) = ((a j + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    push_cast
    linear_combination h1
  have h3 : b j = a j + (k : ℝ) * (2 * Real.pi) := Complex.ofReal_injective h2
  change -a j + b j = (k : ℝ) * (2 * Real.pi)
  linarith

private instance instT2SpaceTorusQuot (M : ℕ) : T2Space (TorusQuot M) :=
  ⟨fun _ _ hxy ↦
    let ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation (torusEmbed_injective.ne hxy)
    ⟨torusEmbed ⁻¹' U, torusEmbed ⁻¹' V, hU.preimage continuous_torusEmbed,
      hV.preimage continuous_torusEmbed, hxU, hyV, hdisj.preimage torusEmbed⟩⟩

private instance instCompactSpaceTorusQuot (M : ℕ) : CompactSpace (TorusQuot M) := by
  refine ⟨?_⟩
  let box : Set (Fin M → ℝ) := Set.pi univ fun _ : Fin M ↦ Icc (0 : ℝ) (2 * Real.pi)
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsurj : univ ⊆ (QuotientAddGroup.mk : (Fin M → ℝ) → TorusQuot M) '' box := by
    intro z _
    induction z using QuotientAddGroup.induction_on with | _ θ => ?_
    let k : Fin M → ℤ := fun j ↦ ⌊θ j / (2 * Real.pi)⌋
    let y : Fin M → ℝ := fun j ↦ θ j - (k j : ℝ) * (2 * Real.pi)
    refine ⟨y, fun j _ ↦ ?_, QuotientAddGroup.eq.mpr ?_⟩
    · have hdiv_ge : (k j : ℝ) ≤ θ j / (2 * Real.pi) := Int.floor_le _
      have hdiv_lt : θ j / (2 * Real.pi) < (k j : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (k j : ℝ) * (2 * Real.pi) ≤ θ j :=
        (le_div_iff₀ Real.two_pi_pos).mp hdiv_ge
      have h2 : θ j ≤ ((k j : ℝ) + 1) * (2 * Real.pi) :=
        ((div_lt_iff₀ Real.two_pi_pos).mp hdiv_lt).le
      dsimp only [y]
      exact ⟨by linarith, by linarith⟩
    · rw [mem_periodLattice_iff]
      intro j
      exact ⟨k j, by dsimp [y]; ring⟩
  exact (hbox_comp.image continuous_quot_mk).of_isClosed_subset isClosed_univ hsurj

private def gridUnitWeight (M : ℕ) : (Fin M → ℤ) → ℝ := fun _ ↦ 1

private instance instIsSubmulGridUnitWeight (M : ℕ) :
    DiscreteConvolution.IsSubmultiplicativeWeight (gridUnitWeight M) :=
  ⟨fun _ ↦ zero_lt_one, rfl, fun _ _ ↦ by norm_num [gridUnitWeight]⟩

private abbrev GridWiener (M : ℕ) :=
  DiscreteConvolution.WeightedAddLpOneAlgebra (Fin M → ℤ) (gridUnitWeight M)

private lemma summable_grid_coeff {M : ℕ} (a : GridWiener M) :
    Summable fun n : Fin M → ℤ ↦ ‖a.coeff n‖ := by
  simpa [gridUnitWeight] using
    DiscreteConvolution.WeightedAddLpOneAlgebra.summable_norm_mul_weight a

private def gridFourierCLM {M : ℕ} (θ : Fin M → ℝ) : GridWiener M →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' n : Fin M → ℤ,
        a.coeff n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))
      map_add' := fun a b ↦ by
        have hs (x : GridWiener M) : Summable fun n : Fin M → ℤ ↦
            x.coeff n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ)) :=
          Summable.of_norm <| (summable_grid_coeff x).congr fun n ↦ by
            rw [norm_mul, show Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ) =
              ((∑ j : Fin M, (n j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        simp only [DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_add, add_mul]
        exact (hs a).tsum_add (hs b)
      map_smul' := fun c a ↦ by
        have hs : Summable fun n : Fin M → ℤ ↦
            a.coeff n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ)) :=
          Summable.of_norm <| (summable_grid_coeff a).congr fun n ↦ by
            rw [norm_mul, show Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ) =
              ((∑ j : Fin M, (n j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        simp only [RingHom.id_apply, smul_eq_mul]
        refine (tsum_congr fun n ↦ ?_).trans (hs.tsum_mul_left c)
        rw [DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_smul, mul_assoc] }
    1 (fun a ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hnorm : Summable fun n : Fin M → ℤ ↦
          ‖a.coeff n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))‖ :=
        (summable_grid_coeff a).congr fun n ↦ by
          rw [norm_mul, show Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ) =
            ((∑ j : Fin M, (n j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      refine (norm_tsum_le_tsum_norm hnorm).trans ?_
      have heq : (∑' n : Fin M → ℤ,
          ‖a.coeff n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))‖) =
          ∑' n : Fin M → ℤ, ‖a.coeff n‖ * gridUnitWeight M n := tsum_congr fun n ↦ by
        rw [norm_mul, show Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ) =
          ((∑ j : Fin M, (n j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, gridUnitWeight, mul_one]
      rw [heq, DiscreteConvolution.WeightedAddLpOneAlgebra.tsum_norm_mul_weight])

private lemma gridFourierCLM_single {M : ℕ} (θ : Fin M → ℝ) (n : Fin M → ℤ) (c : ℂ) :
    gridFourierCLM θ (DiscreteConvolution.WeightedAddLpOneAlgebra.single n c) =
      c * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ)) := by
  change (∑' m : Fin M → ℤ,
    (DiscreteConvolution.WeightedAddLpOneAlgebra.single n c : GridWiener M).coeff m *
      Complex.exp (Complex.I * ∑ j : Fin M, (m j : ℂ) * (θ j : ℂ))) = _
  rw [tsum_eq_single n (fun m hm ↦ by
      rw [DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_single_of_ne c hm, zero_mul]),
    DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_single_self]

private def gridFourierAlgHom {M : ℕ} (θ : Fin M → ℝ) : GridWiener M →ₐ[ℂ] ℂ where
  toFun := gridFourierCLM θ
  map_one' := by
    simp [DiscreteConvolution.WeightedAddLpOneAlgebra.one_def, gridFourierCLM_single]
  map_mul' a b := by
    have h1 (n : Fin M → ℤ) :
        gridFourierCLM θ
          (DiscreteConvolution.WeightedAddLpOneAlgebra.single n (a.coeff n) * b) =
          gridFourierCLM θ
            (DiscreteConvolution.WeightedAddLpOneAlgebra.single n (a.coeff n)) *
            gridFourierCLM θ b := by
      have hL := (DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single b).mapL
        ((gridFourierCLM θ).comp (ContinuousLinearMap.mulLeftRight ℂ (GridWiener M)
          (DiscreteConvolution.WeightedAddLpOneAlgebra.single n (a.coeff n)) 1))
      have hR := ((DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single b).mapL
        (gridFourierCLM θ)).mul_left
        (gridFourierCLM θ (DiscreteConvolution.WeightedAddLpOneAlgebra.single n (a.coeff n)))
      have hU := hL.unique (hR.congr_fun fun m ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one,
          DiscreteConvolution.WeightedAddLpOneAlgebra.single_mul_single, gridFourierCLM_single]
        rw [mul_mul_mul_comm, ← Complex.exp_add]
        refine congrArg _ (congrArg Complex.exp ?_)
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply]; push_cast; ring)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
        mul_one] using hU
    have hL := ((DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single a).mapL
      ((gridFourierCLM θ).comp
        (ContinuousLinearMap.mulLeftRight ℂ (GridWiener M) 1 b))).congr_fun fun n ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
        one_mul] using (h1 n).symm
    have hU := hL.unique
      (((DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single a).mapL
        (gridFourierCLM θ)).mul_right (gridFourierCLM θ b))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
      one_mul] using hU
  map_zero' := (gridFourierCLM θ).map_zero
  map_add' := (gridFourierCLM θ).map_add
  commutes' c := by
    simp [DiscreteConvolution.WeightedAddLpOneAlgebra.algebraMap_eq_single, gridFourierCLM_single]

private lemma continuous_gridFourierAlgHom_left {M : ℕ} (a : GridWiener M) :
    Continuous fun θ : Fin M → ℝ ↦ gridFourierAlgHom θ a := by
  change Continuous fun θ : Fin M → ℝ ↦ ∑' n : Fin M → ℤ,
    a.coeff n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))
  refine continuous_tsum (fun n ↦ by fun_prop) (summable_grid_coeff a) fun n θ ↦ ?_
  rw [norm_mul, show Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ) =
    ((∑ j : Fin M, (n j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma gridFourierAlgHom_eq_of_rel {M : ℕ} (a : GridWiener M) {θ₁ θ₂ : Fin M → ℝ}
    (hrel : -θ₁ + θ₂ ∈ periodLattice M) :
    gridFourierAlgHom θ₁ a = gridFourierAlgHom θ₂ a := by
  obtain ⟨k, hk⟩ : ∃ k : Fin M → ℤ, ∀ j : Fin M, θ₂ j = θ₁ j + (k j : ℝ) * (2 * Real.pi) := by
    choose k hk using mem_periodLattice_iff.mp hrel
    refine ⟨k, fun j ↦ ?_⟩
    have hkj : -θ₁ j + θ₂ j = (k j : ℝ) * (2 * Real.pi) := hk j
    linarith
  change (∑' n : Fin M → ℤ, _) = ∑' n : Fin M → ℤ, _
  refine tsum_congr fun n ↦ congrArg (a.coeff n * ·) ?_
  have hsum : Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ₂ j : ℂ) =
      Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ₁ j : ℂ) +
        ((∑ j : Fin M, n j * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp_rw [hk]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def gridToTorusAlgHom {M : ℕ} : GridWiener M →ₐ[ℂ] C(TorusQuot M, ℂ) where
  toFun a :=
    ⟨fun q ↦ Quotient.liftOn' q (fun θ ↦ gridFourierAlgHom θ a) (fun _ _ h ↦
        gridFourierAlgHom_eq_of_rel a (QuotientAddGroup.leftRel_apply.mp h)),
      continuous_coinduced_dom.mpr (continuous_gridFourierAlgHom_left a)⟩
  map_one' := by
    ext q; induction q using QuotientAddGroup.induction_on with | _ θ => ?_
    exact map_one (gridFourierAlgHom θ)
  map_mul' a b := by
    ext q; induction q using QuotientAddGroup.induction_on with | _ θ => ?_
    exact map_mul (gridFourierAlgHom θ) a b
  map_zero' := by
    ext q; induction q using QuotientAddGroup.induction_on with | _ θ => ?_
    exact map_zero (gridFourierAlgHom θ)
  map_add' a b := by
    ext q; induction q using QuotientAddGroup.induction_on with | _ θ => ?_
    exact map_add (gridFourierAlgHom θ) a b
  commutes' c := by
    ext q; induction q using QuotientAddGroup.induction_on with | _ θ => ?_
    exact AlgHomClass.commutes (gridFourierAlgHom θ) c

private lemma exists_torus_winding_and_trig_poly {M : ℕ} {Ψ₀ : (Fin M → ℝ) → ℂ}
    (hΨ_cont : Continuous Ψ₀)
    (hΨ_per : ∀ (j : Fin M) (x : Fin M → ℝ),
      Ψ₀ (Function.update x j (x j + 2 * Real.pi)) = Ψ₀ x)
    (hΨ_ne : ∀ x : Fin M → ℝ, Ψ₀ x ≠ 0) :
    ∃ (m : Fin M → ℤ) (S : Finset (Fin M → ℤ)) (c : (Fin M → ℤ) → ℂ) (H : (Fin M → ℝ) → ℂ),
      (∀ θ : Fin M → ℝ, Ψ₀ θ =
        Complex.exp (Complex.I * (∑ j : Fin M, (m j : ℂ) * (θ j : ℂ)) + H θ)) ∧
      ∀ θ : Fin M → ℝ,
        ‖H θ - ∑ n ∈ S, c n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))‖ <
          1 / 8 := by
  let f' : C(Fin M → ℝ, {z : ℂ // z ≠ 0}) := ⟨fun θ ↦ ⟨Ψ₀ θ, hΨ_ne θ⟩, hΨ_cont.subtype_mk _⟩
  let z₀ : ℂ := Complex.log (Ψ₀ 0)
  obtain ⟨F, ⟨hF0, hFlift⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f' 0 z₀
      (Subtype.ext (Complex.exp_log (hΨ_ne 0)))
  have hF_exp : ∀ θ : Fin M → ℝ, Complex.exp (F θ) = Ψ₀ θ := fun θ ↦
    congrArg Subtype.val (congr_fun hFlift θ)
  have hex_m : ∀ j : Fin M, ∃ mj : ℤ, ∀ θ : Fin M → ℝ,
      F (Function.update θ j (θ j + 2 * Real.pi)) - F θ =
        (mj : ℂ) * (2 * Real.pi * Complex.I) := fun j ↦ by
    have hdiff_exp : ∀ θ : Fin M → ℝ,
        Complex.exp (F (Function.update θ j (θ j + 2 * Real.pi)) - F θ) = 1 := fun θ ↦ by
      rw [Complex.exp_sub, hF_exp, hF_exp, hΨ_per j θ, div_self (hΨ_ne θ)]
    have hupd_cont : Continuous fun θ : Fin M → ℝ ↦ Function.update θ j (θ j + 2 * Real.pi) :=
      continuous_pi fun i ↦ by
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          exact (continuous_apply i).add continuous_const
        · simp only [Function.update_of_ne hij]; exact continuous_apply i
    have hconst : ∀ θ : Fin M → ℝ,
        F (Function.update θ j (θ j + 2 * Real.pi)) - F θ =
          F (Function.update 0 j (0 + 2 * Real.pi)) - F 0 := fun θ ↦
      Complex.isCoveringMap_exp.const_of_comp
        ((F.continuous.comp hupd_cont).sub F.continuous)
        (fun x₁ x₂ ↦ Subtype.ext (by dsimp; rw [hdiff_exp x₁, hdiff_exp x₂])) θ 0
    obtain ⟨mj, hmj⟩ := Complex.exp_eq_one_iff.mp (hdiff_exp 0)
    exact ⟨mj, fun θ ↦ (hconst θ).trans hmj⟩
  choose m hm using hex_m
  let H : (Fin M → ℝ) → ℂ := fun θ ↦
    F θ - Complex.I * ∑ j : Fin M, (m j : ℂ) * (θ j : ℂ)
  have hH_cont : Continuous H := by
    dsimp only [H]
    fun_prop
  have hH_per_one : ∀ (j : Fin M) (θ : Fin M → ℝ),
      H (Function.update θ j (θ j + 2 * Real.pi)) = H θ := fun j₀ θ ↦ by
    dsimp only [H]
    have hF_step : F (Function.update θ j₀ (θ j₀ + 2 * Real.pi)) =
        F θ + (m j₀ : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hm j₀ θ
    have hsum_step : (∑ j : Fin M, (m j : ℂ) * (Function.update θ j₀ (θ j₀ + 2 * Real.pi) j : ℂ)) =
        (∑ j : Fin M, (m j : ℂ) * (θ j : ℂ)) + (m j₀ : ℂ) * (2 * Real.pi : ℂ) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
      have herase : ∑ x ∈ Finset.univ.erase j₀,
          (m x : ℂ) * (Function.update θ j₀ (θ j₀ + 2 * Real.pi) x : ℂ) =
          ∑ x ∈ Finset.univ.erase j₀, (m x : ℂ) * (θ x : ℂ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [herase, Function.update_self]
      push_cast; ring
    rw [hF_step, hsum_step]
    ring
  have hH_per_int : ∀ (j : Fin M) (k : ℤ) (θ : Fin M → ℝ),
      H (Function.update θ j (θ j + (k : ℝ) * (2 * Real.pi))) = H θ := by
    intro j k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ d ih =>
      intro θ
      have hstep : Function.update θ j (θ j + (((d : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          Function.update (Function.update θ j (θ j + ((d : ℤ) : ℝ) * (2 * Real.pi))) j
            (Function.update θ j (θ j + ((d : ℤ) : ℝ) * (2 * Real.pi)) j + 2 * Real.pi) := by
        ext i; by_cases hi : i = j
        · subst hi
          simp only [Function.update_self, Int.cast_add, Int.cast_natCast, Int.cast_one]
          ring
        · simp [hi]
      rw [hstep, hH_per_one, ih]
    | pred d ih =>
      intro θ
      have hstep : Function.update
            (Function.update θ j (θ j + ((-(d : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) j
            (Function.update θ j (θ j + ((-(d : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) j +
              2 * Real.pi) =
          Function.update θ j (θ j + Int.cast (-(d : ℤ)) * (2 * Real.pi)) := by
        ext i; by_cases hi : i = j
        · subst hi
          simp only [Function.update_self, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
            Int.cast_one]
          ring
        · simp [hi]
      calc H (Function.update θ j (θ j + ((-(d : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
          = H (Function.update
              (Function.update θ j (θ j + ((-(d : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) j
              (Function.update θ j (θ j + ((-(d : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) j +
                2 * Real.pi)) := (hH_per_one j _).symm
        _ = H (Function.update θ j (θ j + Int.cast (-(d : ℤ)) * (2 * Real.pi))) :=
            congrArg H hstep
        _ = H θ := ih θ
  have hH_rel : ∀ {θ₁ θ₂ : Fin M → ℝ}, -θ₁ + θ₂ ∈ periodLattice M → H θ₁ = H θ₂ := by
    intro θ₁ θ₂ hrel
    choose k hk using mem_periodLattice_iff.mp hrel
    have hθ₂ : θ₂ = fun j ↦ θ₁ j + (k j : ℝ) * (2 * Real.pi) := by
      ext j
      have hkj : -θ₁ j + θ₂ j = (k j : ℝ) * (2 * Real.pi) := hk j
      linarith
    rw [hθ₂]
    suffices ∀ U : Finset (Fin M),
        H (fun j ↦ if j ∈ U then θ₁ j + (k j : ℝ) * (2 * Real.pi) else θ₁ j) = H θ₁ by
      simpa using (this Finset.univ).symm
    intro U
    induction U using Finset.cons_induction with
    | empty => simp
    | cons j₀ U hj₀ ih =>
      have hupd : (fun j ↦ if j ∈ Finset.cons j₀ U hj₀ then
            θ₁ j + (k j : ℝ) * (2 * Real.pi) else θ₁ j) =
          Function.update (fun j ↦ if j ∈ U then θ₁ j + (k j : ℝ) * (2 * Real.pi) else θ₁ j) j₀
            ((if j₀ ∈ U then θ₁ j₀ + (k j₀ : ℝ) * (2 * Real.pi) else θ₁ j₀) +
              (k j₀ : ℝ) * (2 * Real.pi)) := by
        ext j; by_cases hj : j = j₀
        · subst hj; simp [hj₀]
        · simp [hj]
      rw [hupd, hH_per_int j₀ (k j₀), ih]
  let H_tor : C(TorusQuot M, ℂ) :=
    ⟨fun q ↦ Quotient.liftOn' q H (fun _ _ h ↦ hH_rel (QuotientAddGroup.leftRel_apply.mp h)),
      continuous_coinduced_dom.mpr hH_cont⟩
  let A_star : StarSubalgebra ℂ C(TorusQuot M, ℂ) :=
    { (gridToTorusAlgHom (M := M)).range with
      star_mem' := by
        rintro _ ⟨a, rfl⟩
        let a_flip : GridWiener M := DiscreteConvolution.WeightedAddLpOneAlgebra.ofCoeff
          (fun n ↦ star (a.coeff (-n))) (by
            simpa [gridUnitWeight] using
              ((Equiv.neg (Fin M → ℤ)).summable_iff.mpr (summable_grid_coeff a)).congr
                fun n ↦ by simp)
        refine ⟨a_flip, ?_⟩
        ext q; induction q using QuotientAddGroup.induction_on with | _ θ => ?_
        change gridFourierAlgHom θ a_flip = star (gridFourierAlgHom θ a)
        change (∑' n : Fin M → ℤ, _) = star (∑' n : Fin M → ℤ, _)
        rw [show star (∑' n : Fin M → ℤ, a.coeff n *
              Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))) =
            ∑' n : Fin M → ℤ, star (a.coeff n *
              Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))) from
          Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin M → ℤ)).tsum_eq]
        refine tsum_congr fun n ↦ ?_
        rw [Equiv.neg_apply, DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_ofCoeff, neg_neg,
          star_mul', RCLike.star_def, ← Complex.exp_conj]
        refine congrArg _ (congrArg Complex.exp ?_)
        simp [Complex.conj_ofReal] }
  have hsep : A_star.SeparatesPoints := by
    intro x y hxy
    have hne := torusEmbed_injective.ne hxy
    have hex_j : ∃ j : Fin M, torusEmbed x j ≠ torusEmbed y j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    let e_j₀ : GridWiener M :=
      DiscreteConvolution.WeightedAddLpOneAlgebra.single (Pi.single j₀ 1) 1
    refine ⟨_, ⟨gridToTorusAlgHom e_j₀, ⟨e_j₀, rfl⟩, rfl⟩, ?_⟩
    have heval : ∀ q : TorusQuot M, gridToTorusAlgHom e_j₀ q = torusEmbed q j₀ := fun q ↦ by
      induction q using QuotientAddGroup.induction_on with | _ θ => ?_
      change gridFourierCLM θ e_j₀ = Complex.exp (Complex.I * (θ j₀ : ℂ))
      rw [gridFourierCLM_single, one_mul]
      refine congrArg Complex.exp (congrArg (Complex.I * ·) ?_)
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    dsimp only
    rwa [heval x, heval y]
  have hdense : A_star.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A_star hsep
  have hmem : H_tor ∈ closure (A_star : Set C(TorusQuot M, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hdense]; trivial
  obtain ⟨_, ⟨p_grid, rfl⟩, hp_dist⟩ := Metric.mem_closure_iff.mp hmem (1 / 16) (by norm_num)
  rw [dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ (by norm_num)] at hp_dist
  have hp_sum := summable_grid_coeff p_grid
  obtain ⟨S, hS_ev⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hp_sum.hasSum (1 / 16) (by norm_num))
  have hS_dist := hS_ev S le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hS_dist
  let Sc : Set (Fin M → ℤ) := (↑S : Set (Fin M → ℤ))ᶜ
  have htail : (∑' n : Sc, ‖p_grid.coeff n.1‖) < 1 / 16 := by
    have hadd := hp_sum.sum_add_tsum_compl (s := S)
    linarith [hS_dist.2]
  refine ⟨m, S, p_grid.coeff, H, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · dsimp only [H]
    rw [add_sub_cancel, hF_exp θ]
  · have h1 : ‖gridFourierAlgHom θ p_grid - H θ‖ < 1 / 16 :=
      hp_dist (QuotientAddGroup.mk θ)
    let g : (Fin M → ℤ) → ℂ := fun n ↦
      p_grid.coeff n * Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ))
    have hg_sum : Summable g := Summable.of_norm <| hp_sum.congr fun n ↦ by
      dsimp only [g]
      rw [norm_mul, show Complex.I * ∑ j : Fin M, (n j : ℂ) * (θ j : ℂ) =
        ((∑ j : Fin M, (n j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hadd := hg_sum.sum_add_tsum_compl (s := S)
    have hsub : gridFourierAlgHom θ p_grid - ∑ n ∈ S, g n = ∑' n : Sc, g n.1 := by
      change (∑' n : Fin M → ℤ, g n) - ∑ n ∈ S, g n = _
      linear_combination -hadd
    have hg_compl_norm : Summable fun n : Sc ↦ ‖g n.1‖ :=
      (hp_sum.comp_injective Subtype.val_injective).congr fun n ↦ by
        dsimp only [Function.comp_def, g]
        rw [norm_mul, show Complex.I * ∑ j : Fin M, (n.1 j : ℂ) * (θ j : ℂ) =
          ((∑ j : Fin M, (n.1 j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : ‖gridFourierAlgHom θ p_grid - ∑ n ∈ S, g n‖ < 1 / 16 := by
      rw [hsub]
      calc ‖∑' n : Sc, g n.1‖
          ≤ ∑' n : Sc, ‖g n.1‖ := norm_tsum_le_tsum_norm hg_compl_norm
        _ = ∑' n : Sc, ‖p_grid.coeff n.1‖ := tsum_congr fun n ↦ by
            dsimp only [g]
            rw [norm_mul, show Complex.I * ∑ j : Fin M, (n.1 j : ℂ) * (θ j : ℂ) =
              ((∑ j : Fin M, (n.1 j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ < 1 / 16 := htail
    have htri := norm_sub_le (H θ - gridFourierAlgHom θ p_grid)
      (∑ n ∈ S, g n - gridFourierAlgHom θ p_grid)
    rw [sub_sub_sub_cancel_right] at htri
    have h1' : ‖H θ - gridFourierAlgHom θ p_grid‖ < 1 / 16 := by rwa [norm_sub_rev]
    have h2' : ‖∑ n ∈ S, g n - gridFourierAlgHom θ p_grid‖ < 1 / 16 := by rwa [norm_sub_rev]
    dsimp only [g] at htri h2'
    linarith

/-! ### Part 3: Discrete Wiener algebra `ℓ¹(ℝ, ℂ)`, Bohr character density, and `fact_disc` -/

private def realUnitWeight : ℝ → ℝ := fun _ ↦ 1

private instance instIsSubmulRealUnitWeight :
    DiscreteConvolution.IsSubmultiplicativeWeight realUnitWeight :=
  ⟨fun _ ↦ zero_lt_one, rfl, fun _ _ ↦ by norm_num [realUnitWeight]⟩

private abbrev RealWiener :=
  DiscreteConvolution.WeightedAddLpOneAlgebra ℝ realUnitWeight

private instance instNormedAlgebraRealWiener : NormedAlgebra ℝ RealWiener :=
  NormedAlgebra.restrictScalars ℝ ℂ RealWiener

private lemma summable_real_coeff (a : RealWiener) :
    Summable fun x : ℝ ↦ ‖a.coeff x‖ := by
  simpa [realUnitWeight] using
    DiscreteConvolution.WeightedAddLpOneAlgebra.summable_norm_mul_weight a

private lemma norm_realWiener_eq_tsum (a : RealWiener) :
    ‖a‖ = ∑' x : ℝ, ‖a.coeff x‖ := by
  simpa [realUnitWeight] using
    (DiscreteConvolution.WeightedAddLpOneAlgebra.tsum_norm_mul_weight a).symm

private def realFourierCLM (t : ℝ) : RealWiener →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' x : ℝ, a.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
      map_add' := fun a b ↦ by
        have hs (y : RealWiener) : Summable fun x : ℝ ↦
            y.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
          Summable.of_norm <| (summable_real_coeff y).congr fun x ↦ by
            rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) =
              ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        simp only [DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_add, add_mul]
        exact (hs a).tsum_add (hs b)
      map_smul' := fun c a ↦ by
        have hs : Summable fun x : ℝ ↦
            a.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
          Summable.of_norm <| (summable_real_coeff a).congr fun x ↦ by
            rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) =
              ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        simp only [RingHom.id_apply, smul_eq_mul]
        refine (tsum_congr fun x ↦ ?_).trans (hs.tsum_mul_left c)
        rw [DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_smul, mul_assoc] }
    1 (fun a ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hnorm : Summable fun x : ℝ ↦
          ‖a.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ :=
        (summable_real_coeff a).congr fun x ↦ by
          rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) =
            ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      refine (norm_tsum_le_tsum_norm hnorm).trans ?_
      rw [norm_realWiener_eq_tsum]
      exact le_of_eq (tsum_congr fun x ↦ by
        rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) =
          ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]))

private lemma realFourierCLM_single (t x : ℝ) (c : ℂ) :
    realFourierCLM t (DiscreteConvolution.WeightedAddLpOneAlgebra.single x c) =
      c * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  change (∑' y : ℝ,
    (DiscreteConvolution.WeightedAddLpOneAlgebra.single x c : RealWiener).coeff y *
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) = _
  rw [tsum_eq_single x (fun y hy ↦ by
      rw [DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_single_of_ne c hy, zero_mul]),
    DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_single_self]

private def realFourierHom (t : ℝ) : RealWiener →ₐ[ℂ] ℂ where
  toFun := realFourierCLM t
  map_one' := by
    simp [DiscreteConvolution.WeightedAddLpOneAlgebra.one_def, realFourierCLM_single]
  map_mul' a b := by
    have h1 (x : ℝ) :
        realFourierCLM t
          (DiscreteConvolution.WeightedAddLpOneAlgebra.single x (a.coeff x) * b) =
          realFourierCLM t
            (DiscreteConvolution.WeightedAddLpOneAlgebra.single x (a.coeff x)) *
            realFourierCLM t b := by
      have hL := (DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single b).mapL
        ((realFourierCLM t).comp (ContinuousLinearMap.mulLeftRight ℂ RealWiener
          (DiscreteConvolution.WeightedAddLpOneAlgebra.single x (a.coeff x)) 1))
      have hR := ((DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single b).mapL
        (realFourierCLM t)).mul_left
        (realFourierCLM t (DiscreteConvolution.WeightedAddLpOneAlgebra.single x (a.coeff x)))
      have hU := hL.unique (hR.congr_fun fun y ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, mul_one,
          DiscreteConvolution.WeightedAddLpOneAlgebra.single_mul_single, realFourierCLM_single]
        rw [mul_mul_mul_comm, ← Complex.exp_add]
        exact congrArg _ (congrArg Complex.exp (by push_cast; ring)))
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
        mul_one] using hU
    have hL := ((DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single a).mapL
      ((realFourierCLM t).comp
        (ContinuousLinearMap.mulLeftRight ℂ RealWiener 1 b))).congr_fun fun x ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
        one_mul] using (h1 x).symm
    have hU := hL.unique
      (((DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single a).mapL
        (realFourierCLM t)).mul_right (realFourierCLM t b))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
      one_mul] using hU
  map_zero' := (realFourierCLM t).map_zero
  map_add' := (realFourierCLM t).map_add
  commutes' c := by
    simp [DiscreteConvolution.WeightedAddLpOneAlgebra.algebraMap_eq_single, realFourierCLM_single]

private lemma realFourierHom_apply (t : ℝ) (a : RealWiener) :
    realFourierHom t a = ∑' x : ℝ, a.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := rfl

private lemma realFourierHom_single (t x : ℝ) (c : ℂ) :
    realFourierHom t (DiscreteConvolution.WeightedAddLpOneAlgebra.single x c) =
      c * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
  realFourierCLM_single t x c

private lemma norm_realFourierHom_le (t : ℝ) (a : RealWiener) :
    ‖realFourierHom t a‖ ≤ ‖a‖ :=
  (realFourierCLM t).le_opNorm a |>.trans (by
    have hop : ‖realFourierCLM t‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    nlinarith [norm_nonneg a])

private lemma continuous_realFourierHom_left (a : RealWiener) :
    Continuous fun t : ℝ ↦ realFourierHom t a := by
  simp only [realFourierHom_apply]
  refine continuous_tsum (fun x ↦ by fun_prop) (summable_real_coeff a) fun x t ↦ ?_
  rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) =
    ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma realFourierHom_exp (t : ℝ) (a : RealWiener) :
    realFourierHom t (NormedSpace.exp a) = Complex.exp (realFourierHom t a) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (realFourierHom t)
    (realFourierCLM t).continuous a
    ((NormedSpace.expSeries_radius_eq_top ℂ RealWiener).symm ▸ edist_lt_top _ _)

private lemma exists_realFourierHom_approx_character
    (φ : WeakDual.characterSpace ℂ RealWiener) (b : RealWiener) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, ‖realFourierHom s b - φ b‖ < ε := by
  let χ : ℝ → ℂ := fun x ↦ φ (DiscreteConvolution.WeightedAddLpOneAlgebra.single x 1)
  have hχ_zero : χ 0 = 1 := by
    dsimp [χ]; rw [← DiscreteConvolution.WeightedAddLpOneAlgebra.one_def, map_one]
  have hχ_add : ∀ x y : ℝ, χ (x + y) = χ x * χ y := fun x y ↦ by
    dsimp [χ]
    rw [← map_mul φ, DiscreteConvolution.WeightedAddLpOneAlgebra.single_mul_single, mul_one]
  have hχ_norm : ∀ x : ℝ, ‖χ x‖ = 1 := fun x ↦ by
    have hmul1 : χ x * χ (-x) = 1 := by rw [← hχ_add, add_neg_cancel, hχ_zero]
    have hle_pos : ∀ y : ℝ, ‖χ y‖ ≤ 1 := fun y ↦ by
      have hspec := spectrum.subset_closedBall_norm
        (DiscreteConvolution.WeightedAddLpOneAlgebra.single y 1 : RealWiener)
        (WeakDual.CharacterSpace.apply_mem_spectrum φ _)
      rw [Metric.mem_closedBall, dist_zero_right,
        DiscreteConvolution.WeightedAddLpOneAlgebra.norm_single, realUnitWeight, norm_one,
        mul_one] at hspec
      exact hspec
    have hprod : ‖χ x‖ * ‖χ (-x)‖ = 1 := by simpa [norm_mul] using congrArg norm hmul1
    nlinarith [norm_nonneg (χ x), norm_nonneg (χ (-x)), hle_pos x, hle_pos (-x)]
  have hχ_int_mul : ∀ (k : ℤ) (x : ℝ), χ ((k : ℝ) * x) = (χ x) ^ k := fun k x ↦ by
    induction k using Int.induction_on with
    | zero => simp [hχ_zero]
    | succ n ih =>
      have h0 : χ x ≠ 0 := fun h ↦ by
        have hnx := hχ_norm x; rw [h, norm_zero] at hnx; exact zero_ne_one hnx
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hχ_add, ih, zpow_add_one₀ h0]
    | pred n ih =>
      have h0 : χ x ≠ 0 := fun h ↦ by
        have hnx := hχ_norm x; rw [h, norm_zero] at hnx; exact zero_ne_one hnx
      have hstep : χ (((-(n : ℤ) - 1 : ℤ) : ℝ) * x) * χ x = χ (Int.cast (-(n : ℤ)) * x) := by
        rw [← hχ_add]
        congr 1; push_cast; ring
      rw [ih] at hstep
      rw [zpow_sub_one₀ h0]
      exact mul_right_cancel₀ h0 (by rw [hstep, inv_mul_cancel_right₀ h0])
  have hχ_sum : ∀ {M : ℕ} (A : Fin M → ℤ) (β : Fin M → ℝ),
      χ (∑ j : Fin M, (A j : ℝ) * β j) = ∏ j : Fin M, (χ (β j)) ^ (A j) := by
    intro M A β
    suffices ∀ U : Finset (Fin M),
        χ (∑ j ∈ U, (A j : ℝ) * β j) = ∏ j ∈ U, (χ (β j)) ^ (A j) from this Finset.univ
    intro U
    induction U using Finset.cons_induction with
    | empty => simp [hχ_zero]
    | cons j₀ U hj₀ ih =>
      rw [Finset.sum_cons, Finset.prod_cons, hχ_add, hχ_int_mul, ih]
  have hφ_tsum : φ b = ∑' x : ℝ, b.coeff x * χ x := by
    have hL := (DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single b).mapL
      (WeakDual.CharacterSpace.toCLM φ)
    have hterm : (fun x : ℝ ↦ (WeakDual.CharacterSpace.toCLM φ)
        (DiscreteConvolution.WeightedAddLpOneAlgebra.single x (b.coeff x))) =
        fun x : ℝ ↦ b.coeff x * χ x := by
      ext x
      have hsmul : (DiscreteConvolution.WeightedAddLpOneAlgebra.single x (b.coeff x) : RealWiener) =
          b.coeff x • DiscreteConvolution.WeightedAddLpOneAlgebra.single x 1 := by
        rw [← DiscreteConvolution.WeightedAddLpOneAlgebra.single_smul, mul_one]
      change φ (DiscreteConvolution.WeightedAddLpOneAlgebra.single x (b.coeff x)) = _
      rw [hsmul, map_smul φ, smul_eq_mul]
    rw [hterm] at hL
    exact hL.tsum_eq.symm
  have hb_sum := summable_real_coeff b
  obtain ⟨F₀, hF₀_ev⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp hb_sum.hasSum (ε / 3) (by positivity))
  have hF₀_dist := hF₀_ev F₀ le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hF₀_dist
  let Fc : Set ℝ := (↑F₀ : Set ℝ)ᶜ
  have htail : (∑' x : Fc, ‖b.coeff x.1‖) < ε / 3 := by
    have hadd := hb_sum.sum_add_tsum_compl (s := F₀)
    linarith [hF₀_dist.2]
  let e : Fin F₀.card ≃ F₀ := F₀.equivFin.symm
  let u : Fin F₀.card → ℝ := fun k ↦ (e k).1
  have hempty : LinearIndependent ℚ (Fin.elim0 : Fin 0 → ℝ) := linearIndependent_empty_type
  obtain ⟨M, _, β, _, A, _, hβ_indep, _, hu_eq⟩ := exists_rat_indep_int_comb_extending hempty u
  let θ : Fin M → ℝ := fun j ↦ Complex.arg (χ (β j))
  have hexp_θ : ∀ j : Fin M, Complex.exp (Complex.I * (θ j : ℂ)) = χ (β j) := fun j ↦ by
    simpa [θ, hχ_norm (β j), mul_comm] using Complex.norm_mul_exp_arg_mul_I (χ (β j))
  let Φ : (Fin M → ℝ) → ℂ := fun t ↦
    ∑ k : Fin F₀.card, b.coeff (u k) *
      Complex.exp (Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (t j : ℂ))
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  have hΦ_per : ∀ (j₀ : Fin M) (t : Fin M → ℝ),
      Φ (Function.update t j₀ (t j₀ + 2 * Real.pi / β j₀)) = Φ t := fun j₀ t ↦ by
    have hβ_ne : β j₀ ≠ 0 := hβ_indep.ne_zero j₀
    dsimp only [Φ]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.coeff (u k) * ·) ?_
    have hsum : Complex.I * ∑ j : Fin M,
        (A k j : ℂ) * (β j : ℂ) * (Function.update t j₀ (t j₀ + 2 * Real.pi / β j₀) j : ℂ) =
        Complex.I * (∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (t j : ℂ)) +
          (A k j₀ : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
      have herase : ∑ j ∈ Finset.univ.erase j₀,
          (A k j : ℂ) * (β j : ℂ) * (Function.update t j₀ (t j₀ + 2 * Real.pi / β j₀) j : ℂ) =
          ∑ j ∈ Finset.univ.erase j₀, (A k j : ℂ) * (β j : ℂ) * (t j : ℂ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase, Function.update_self]
      have hβc_ne : (β j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_ne
      push_cast; field_simp [hβc_ne]; ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let t₀ : Fin M → ℝ := fun j ↦ θ j / β j
  obtain ⟨s, hs_lt⟩ := exists_diag_approx_of_periodic_linearIndependent hβ_indep hΦ_cont hΦ_per t₀
    (by positivity : 0 < ε / 3)
  have hΦ_diag : Φ (fun _ ↦ s) =
      ∑ x ∈ F₀, b.coeff x * Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) := by
    rw [← F₀.sum_coe_sort (fun x ↦ b.coeff x * Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))),
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.coeff (u k) * ·) ?_
    congr 1
    have hu_k := hu_eq k
    change Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (s : ℂ) =
      Complex.I * (s : ℂ) * (u k : ℂ)
    rw [hu_k]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hΦ_t₀ : Φ t₀ = ∑ x ∈ F₀, b.coeff x * χ x := by
    rw [← F₀.sum_coe_sort (fun x ↦ b.coeff x * χ x), ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.coeff (u k) * ·) ?_
    change Complex.exp (Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (t₀ j : ℂ)) = χ (u k)
    rw [hu_eq k, hχ_sum (A k) β]
    have hsum_θ : Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (t₀ j : ℂ) =
        ∑ j : Fin M, (A k j : ℂ) * (Complex.I * (θ j : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hβc_ne : (β j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ_indep.ne_zero j)
      dsimp only [t₀]; push_cast; field_simp [hβc_ne]
    rw [hsum_θ, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_int_mul, hexp_θ j]
  have htrunc_fourier :
      ‖realFourierHom s b - Φ (fun _ ↦ s)‖ < ε / 3 := by
    rw [hΦ_diag, realFourierHom_apply]
    let g : ℝ → ℂ := fun x ↦ b.coeff x * Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))
    have hg_sum : Summable g := Summable.of_norm <| hb_sum.congr fun x ↦ by
      dsimp only [g]
      rw [norm_mul, show Complex.I * (s : ℂ) * (x : ℂ) =
        ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hadd := hg_sum.sum_add_tsum_compl (s := F₀)
    have hsub : (∑' x : ℝ, g x) - ∑ x ∈ F₀, g x = ∑' x : Fc, g x.1 := by
      linear_combination -hadd
    have hg_compl : Summable fun x : Fc ↦ ‖g x.1‖ :=
      (hb_sum.comp_injective Subtype.val_injective).congr fun x ↦ by
        dsimp only [Function.comp_def, g]
        rw [norm_mul, show Complex.I * (s : ℂ) * (x.1 : ℂ) =
          ((s * x.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    change ‖(∑' x : ℝ, g x) - ∑ x ∈ F₀, g x‖ < ε / 3
    rw [hsub]
    calc ‖∑' x : Fc, g x.1‖
        ≤ ∑' x : Fc, ‖g x.1‖ := norm_tsum_le_tsum_norm hg_compl
      _ = ∑' x : Fc, ‖b.coeff x.1‖ := tsum_congr fun x ↦ by
          dsimp only [g]
          rw [norm_mul, show Complex.I * (s : ℂ) * (x.1 : ℂ) =
            ((s * x.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      _ < ε / 3 := htail
  have htrunc_char : ‖φ b - Φ t₀‖ < ε / 3 := by
    rw [hΦ_t₀, hφ_tsum]
    let g : ℝ → ℂ := fun x ↦ b.coeff x * χ x
    have hg_sum : Summable g := Summable.of_norm <| hb_sum.congr fun x ↦ by
      dsimp only [g]; rw [norm_mul, hχ_norm x, mul_one]
    have hadd := hg_sum.sum_add_tsum_compl (s := F₀)
    have hsub : (∑' x : ℝ, g x) - ∑ x ∈ F₀, g x = ∑' x : Fc, g x.1 := by
      linear_combination -hadd
    have hg_compl : Summable fun x : Fc ↦ ‖g x.1‖ :=
      (hb_sum.comp_injective Subtype.val_injective).congr fun x ↦ by
        dsimp only [Function.comp_def, g]; rw [norm_mul, hχ_norm x.1, mul_one]
    change ‖(∑' x : ℝ, g x) - ∑ x ∈ F₀, g x‖ < ε / 3
    rw [hsub]
    calc ‖∑' x : Fc, g x.1‖
        ≤ ∑' x : Fc, ‖g x.1‖ := norm_tsum_le_tsum_norm hg_compl
      _ = ∑' x : Fc, ‖b.coeff x.1‖ := tsum_congr fun x ↦ by
          dsimp only [g]; rw [norm_mul, hχ_norm x.1, mul_one]
      _ < ε / 3 := htail
  refine ⟨s, ?_⟩
  have hsplit : realFourierHom s b - φ b =
      (realFourierHom s b - Φ (fun _ ↦ s)) + (Φ (fun _ ↦ s) - Φ t₀) - (φ b - Φ t₀) := by ring
  rw [hsplit]
  have htri1 := norm_sub_le
    ((realFourierHom s b - Φ (fun _ ↦ s)) + (Φ (fun _ ↦ s) - Φ t₀))
    (φ b - Φ t₀)
  have htri2 := norm_add_le (realFourierHom s b - Φ (fun _ ↦ s)) (Φ (fun _ ↦ s) - Φ t₀)
  linarith

private lemma exists_exp_of_re_realFourierHom_ge {v : RealWiener}
    (hre : ∀ t : ℝ, (1 / 2 : ℝ) ≤ (realFourierHom t v).re) :
    ∃ q : RealWiener, NormedSpace.exp q = v := by
  have hφ_re : ∀ φ : WeakDual.characterSpace ℂ RealWiener, 0 < (φ v).re := fun φ ↦ by
    obtain ⟨s, hs⟩ := exists_realFourierHom_approx_character φ v (ε := 1 / 4) (by norm_num)
    have hre_diff : |(realFourierHom s v - φ v).re| < 1 / 4 :=
      (Complex.abs_re_le_norm _).trans_lt hs
    have hbounds := abs_lt.mp hre_diff
    rw [Complex.sub_re] at hbounds
    linarith [hre s]
  have hcont_alg : Continuous (algebraMap ℂ RealWiener) :=
    (continuous_id.smul continuous_const).congr fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
  let γ : Icc (0 : ℝ) 1 → RealWiener := fun s ↦
    algebraMap ℂ RealWiener (((1 - (s : ℝ)) : ℝ) : ℂ) + algebraMap ℂ RealWiener ((s : ℝ) : ℂ) * v
  have hγ_unit : ∀ s : Icc (0 : ℝ) 1, IsUnit (γ s) := fun s ↦ by
    by_contra hnu
    obtain ⟨φ, hφ0⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
    have hpos : 0 < (φ (γ s)).re := by
      rw [show φ (γ s) = (((1 - (s : ℝ)) : ℝ) : ℂ) + ((s : ℝ) : ℂ) * φ v by
        dsimp only [γ]; rw [map_add, map_mul, AlgHomClass.commutes φ, AlgHomClass.commutes φ]; rfl]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
      · rw [← hs0]; norm_num
      · nlinarith [s.2.2, hφ_re φ]
    rw [hφ0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  let γu : Icc (0 : ℝ) 1 → RealWienerˣ := fun s ↦ (hγ_unit s).unit
  have hγu_cont : Continuous γu := Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr <|
    (hcont_alg.comp (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_subtype_val))).add
      ((hcont_alg.comp (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
        continuous_const)
  have hγu0 : γu ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 := Units.ext (by simp [γu, γ])
  have hpre : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) :=
    @isPreconnected_univ _ _ (Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected)
  have hcomp_mem : γu ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∈
      connectedComponent (1 : RealWienerˣ) := by
    rw [← hγu0]
    exact (hpre.image γu hγu_cont.continuousOn).subset_connectedComponent
      ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial, rfl⟩
      ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, trivial, rfl⟩
  rw [NormedSpace.connectedComponent_one_eq_preimage_range_exp] at hcomp_mem
  obtain ⟨q, hq⟩ := hcomp_mem
  refine ⟨q, hq.trans ?_⟩
  change (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ : RealWiener) = v
  dsimp only [γ]
  simp [← DiscreteConvolution.WeightedAddLpOneAlgebra.one_def]

private def conjCoeffReal (a : RealWiener) : RealWiener :=
  DiscreteConvolution.WeightedAddLpOneAlgebra.ofCoeff (fun x : ℝ ↦ star (a.coeff x)) (by
    simpa [realUnitWeight] using summable_real_coeff a)

private lemma realFourierHom_conjCoeffReal (t : ℝ) (a : RealWiener) :
    realFourierHom t (conjCoeffReal a) = star (realFourierHom (-t) a) := by
  rw [realFourierHom_apply, realFourierHom_apply,
    show star (∑' x : ℝ, a.coeff x * Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ))) =
      ∑' x : ℝ, star (a.coeff x * Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ))) from
      Complex.conjCLE.map_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [conjCoeffReal, DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_ofCoeff, star_mul',
    RCLike.star_def, ← Complex.exp_conj]
  refine congrArg _ (congrArg Complex.exp ?_)
  simp [Complex.conj_ofReal]

private lemma exists_drift_and_real_l1_log_of_realWiener {a : RealWiener}
    (hre : ∀ x : ℝ, (a.coeff x).im = 0) (h0 : realFourierHom 0 a = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hge : ∀ t : ℝ, c₀ ≤ ‖realFourierHom t a‖) :
    ∃ (γ : ℝ) (b : ℝ → ℝ), b 0 = 0 ∧ Summable (fun x : ℝ ↦ |b x|) ∧
      ∀ t : ℝ, realFourierHom t a =
        Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) +
          ∑' x : ℝ, (b x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1)) := by
  have ha_sum := summable_real_coeff a
  obtain ⟨F_a, hFa_ev⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp ha_sum.hasSum (c₀ / 8) (by positivity))
  have hFa_dist := hFa_ev F_a le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hFa_dist
  let Fac : Set ℝ := (↑F_a : Set ℝ)ᶜ
  have htail_a : (∑' x : Fac, ‖a.coeff x.1‖) < c₀ / 8 := by
    have hadd := ha_sum.sum_add_tsum_compl (s := F_a)
    linarith [hFa_dist.2]
  let a₀ : RealWiener :=
    ∑ x ∈ F_a, DiscreteConvolution.WeightedAddLpOneAlgebra.single x (a.coeff x)
  have ha_diff_norm : ‖a - a₀‖ < c₀ / 8 := by
    rw [norm_realWiener_eq_tsum]
    have hcoeff : ∀ x : ℝ, ‖(a - a₀).coeff x‖ =
        Fac.indicator (fun y ↦ ‖a.coeff y‖) x := fun x ↦ by
      simp only [a₀, DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_sub,
        DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_sum]
      by_cases hx : x ∈ F_a
      · have hsum_x : (∑ y ∈ F_a,
            (DiscreteConvolution.WeightedAddLpOneAlgebra.single y
              (a.coeff y) : RealWiener).coeff x) = a.coeff x := by
          rw [Finset.sum_eq_single x]
          · exact DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_single_self x _
          · intro _ _ hyx
            exact DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_single_of_ne _ hyx.symm
          · intro h; exact absurd hx h
        have hnot : x ∉ Fac := fun h ↦ h hx
        rw [hsum_x, sub_self, norm_zero, indicator_of_notMem hnot]
      · have hsum_0 : (∑ y ∈ F_a,
            (DiscreteConvolution.WeightedAddLpOneAlgebra.single y
              (a.coeff y) : RealWiener).coeff x) = 0 :=
          Finset.sum_eq_zero fun _ hy ↦
            DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_single_of_ne _
              fun hxy ↦ hx (hxy ▸ hy)
        have hmem : x ∈ Fac := hx
        rw [hsum_0, sub_zero, indicator_of_mem hmem]
    simp_rw [hcoeff]
    rwa [tsum_subtype Fac (fun y ↦ ‖a.coeff y‖)] at htail_a
  have ha₀_ge : ∀ t : ℝ, (7 / 8 : ℝ) * c₀ ≤ ‖realFourierHom t a₀‖ := fun t ↦ by
    have hdiff_t : ‖realFourierHom t a - realFourierHom t a₀‖ < c₀ / 8 := by
      rw [← map_sub]
      exact (norm_realFourierHom_le t (a - a₀)).trans_lt ha_diff_norm
    have htri := norm_add_le (realFourierHom t a₀) (realFourierHom t a - realFourierHom t a₀)
    rw [add_sub_cancel] at htri
    linarith [hge t]
  have ha₀_ne : ∀ t : ℝ, realFourierHom t a₀ ≠ 0 := fun t h0 ↦ by
    have h := ha₀_ge t; rw [h0, norm_zero] at h; linarith
  let e_a : Fin F_a.card ≃ F_a := F_a.equivFin.symm
  let u_a : Fin F_a.card → ℝ := fun k ↦ (e_a k).1
  obtain ⟨M, _, β, _, A, _, hβ_indep, _, hu_a⟩ :=
    exists_rat_indep_int_comb_extending (linearIndependent_empty_type :
      LinearIndependent ℚ (Fin.elim0 : Fin 0 → ℝ)) u_a
  let Ψ₀ : (Fin M → ℝ) → ℂ := fun θ ↦
    ∑ k : Fin F_a.card, a.coeff (u_a k) *
      Complex.exp (Complex.I * ∑ j : Fin M, (A k j : ℂ) * (θ j : ℂ))
  have hΨ₀_cont : Continuous Ψ₀ := by dsimp only [Ψ₀]; fun_prop
  have hΨ₀_per : ∀ (j₀ : Fin M) (θ : Fin M → ℝ),
      Ψ₀ (Function.update θ j₀ (θ j₀ + 2 * Real.pi)) = Ψ₀ θ := fun j₀ θ ↦ by
    dsimp only [Ψ₀]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (a.coeff (u_a k) * ·) ?_
    have hsum : Complex.I * ∑ j : Fin M,
        (A k j : ℂ) * (Function.update θ j₀ (θ j₀ + 2 * Real.pi) j : ℂ) =
        Complex.I * (∑ j : Fin M, (A k j : ℂ) * (θ j : ℂ)) +
          (A k j₀ : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
      have herase : ∑ j ∈ Finset.univ.erase j₀,
          (A k j : ℂ) * (Function.update θ j₀ (θ j₀ + 2 * Real.pi) j : ℂ) =
          ∑ j ∈ Finset.univ.erase j₀, (A k j : ℂ) * (θ j : ℂ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase, Function.update_self]
      push_cast; ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hΨ₀_diag : ∀ t : ℝ, Ψ₀ (fun j ↦ β j * t) = realFourierHom t a₀ := fun t ↦ by
    dsimp only [a₀]
    rw [map_sum]
    simp_rw [realFourierHom_single]
    rw [← F_a.sum_coe_sort (fun x ↦ a.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))),
      ← Equiv.sum_comp e_a]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (a.coeff (u_a k) * ·) ?_
    congr 1
    change Complex.I * ∑ j : Fin M, (A k j : ℂ) * ((β j * t : ℝ) : ℂ) =
      Complex.I * (t : ℂ) * (u_a k : ℂ)
    rw [hu_a k]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hΨ₀_ne : ∀ θ : Fin M → ℝ, Ψ₀ θ ≠ 0 := fun θ hzero ↦ by
    let Φ_sc : (Fin M → ℝ) → ℂ := fun x ↦ Ψ₀ (fun j ↦ β j * x j)
    have hΦ_sc_cont : Continuous Φ_sc :=
      hΨ₀_cont.comp (continuous_pi fun j ↦ continuous_const.mul (continuous_apply j))
    have hΦ_sc_per : ∀ (j₀ : Fin M) (x : Fin M → ℝ),
        Φ_sc (Function.update x j₀ (x j₀ + 2 * Real.pi / β j₀)) = Φ_sc x := fun j₀ x ↦ by
      have hupd : (fun j ↦ β j * Function.update x j₀ (x j₀ + 2 * Real.pi / β j₀) j) =
          Function.update (fun j ↦ β j * x j) j₀ ((fun j ↦ β j * x j) j₀ + 2 * Real.pi) := by
        ext j; by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self]
          have hne := hβ_indep.ne_zero j; field_simp [hne]
        · simp [hj]
      dsimp only [Φ_sc]
      rw [hupd, hΨ₀_per]
    have hΦ_sc_diag : ∀ s : ℝ, (7 / 8 : ℝ) * c₀ ≤ ‖Φ_sc (fun _ ↦ s)‖ := fun s ↦ by
      dsimp only [Φ_sc]
      rw [hΨ₀_diag s]
      exact ha₀_ge s
    have hlow := le_norm_of_periodic_linearIndependent_diag hβ_indep hΦ_sc_cont hΦ_sc_per
      hΦ_sc_diag (fun j ↦ θ j / β j)
    have heval : Φ_sc (fun j ↦ θ j / β j) = Ψ₀ θ := by
      dsimp only [Φ_sc]
      congr 1; ext j
      exact mul_div_cancel₀ (θ j) (hβ_indep.ne_zero j)
    rw [heval, hzero, norm_zero] at hlow
    linarith
  obtain ⟨m, S, c_S, H, hΨ₀_exp, hH_approx⟩ :=
    exists_torus_winding_and_trig_poly hΨ₀_cont hΨ₀_per hΨ₀_ne
  let γ : ℝ := ∑ j : Fin M, (m j : ℝ) * β j
  let p : RealWiener := ∑ n ∈ S,
    DiscreteConvolution.WeightedAddLpOneAlgebra.single
      (∑ j : Fin M, (n j : ℝ) * β j) (c_S n)
  have hp_eval : ∀ t : ℝ, realFourierHom t p =
      ∑ n ∈ S, c_S n *
        Complex.exp (Complex.I * ∑ j : Fin M, (n j : ℂ) * ((β j * t : ℝ) : ℂ)) := fun t ↦ by
    dsimp only [p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [realFourierHom_single]
    refine congrArg _ (congrArg Complex.exp ?_)
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  let v : RealWiener :=
    a * DiscreteConvolution.WeightedAddLpOneAlgebra.single (-γ) 1 * NormedSpace.exp (-p)
  have hv_re : ∀ t : ℝ, (1 / 2 : ℝ) ≤ (realFourierHom t v).re := fun t ↦ by
    let z₁ : ℂ := realFourierHom t a / realFourierHom t a₀
    let w : ℂ := H (fun j ↦ β j * t) - realFourierHom t p
    have hv_eq : realFourierHom t v = z₁ * Complex.exp w := by
      dsimp only [v, z₁, w]
      simp only [map_mul, map_neg, realFourierHom_single, one_mul, realFourierHom_exp]
      have ha₀_val : realFourierHom t a₀ =
          Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) + H (fun j ↦ β j * t)) := by
        rw [← hΨ₀_diag t, hΨ₀_exp (fun j ↦ β j * t)]
        refine congrArg Complex.exp (congrArg (· + H (fun j ↦ β j * t)) ?_)
        dsimp only [γ]; push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [div_eq_mul_inv, ha₀_val, ← Complex.exp_neg]
      simp only [mul_assoc, ← Complex.exp_add]
      exact congrArg _ (congrArg Complex.exp (by push_cast; ring))
    have hz₁_sub : ‖z₁ - 1‖ ≤ 1 / 7 := by
      have hsub : z₁ - 1 = (realFourierHom t a - realFourierHom t a₀) / realFourierHom t a₀ :=
        div_sub_one (ha₀_ne t)
      have hnum : ‖realFourierHom t a - realFourierHom t a₀‖ ≤ c₀ / 8 := by
        rw [← map_sub]
        exact (norm_realFourierHom_le t (a - a₀)).trans ha_diff_norm.le
      have hden : (7 / 8 : ℝ) * c₀ ≤ ‖realFourierHom t a₀‖ := ha₀_ge t
      rw [hsub, norm_div]
      calc ‖realFourierHom t a - realFourierHom t a₀‖ / ‖realFourierHom t a₀‖
          ≤ (c₀ / 8) / ((7 / 8 : ℝ) * c₀) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 1 / 7 := by field_simp [hc₀.ne']
    have hz₁_norm : ‖z₁‖ ≤ 8 / 7 := by
      have htri := norm_add_le (z₁ - 1) 1
      rw [sub_add_cancel, norm_one] at htri
      linarith
    have hw_lt : ‖w‖ < 1 / 8 := by
      dsimp only [w]
      rw [hp_eval t]
      exact hH_approx (fun j ↦ β j * t)
    have hexp_w : ‖Complex.exp w - 1‖ < 1 / 4 := by
      calc ‖Complex.exp w - 1‖
          ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le (hw_lt.le.trans (by norm_num))
        _ < 1 / 4 := by linarith
    have hv_sub_one : ‖realFourierHom t v - 1‖ < 1 / 2 := by
      rw [hv_eq, show z₁ * Complex.exp w - 1 = z₁ * (Complex.exp w - 1) + (z₁ - 1) by ring]
      calc ‖z₁ * (Complex.exp w - 1) + (z₁ - 1)‖
          ≤ ‖z₁ * (Complex.exp w - 1)‖ + ‖z₁ - 1‖ := norm_add_le _ _
        _ = ‖z₁‖ * ‖Complex.exp w - 1‖ + ‖z₁ - 1‖ := by rw [norm_mul]
        _ ≤ (8 / 7 : ℝ) * (1 / 4) + 1 / 7 :=
            add_le_add (mul_le_mul hz₁_norm hexp_w.le (norm_nonneg _) (by positivity)) hz₁_sub
        _ < 1 / 2 := by norm_num
    have hre_abs : |(realFourierHom t v - 1).re| < 1 / 2 :=
      (Complex.abs_re_le_norm _).trans_lt hv_sub_one
    have hbounds := abs_lt.mp hre_abs
    rw [Complex.sub_re, Complex.one_re] at hbounds
    linarith
  obtain ⟨q, hq⟩ := exists_exp_of_re_realFourierHom_ge hv_re
  let w₀ : RealWiener := q + p
  have ha_eq : a = DiscreteConvolution.WeightedAddLpOneAlgebra.single γ 1 * NormedSpace.exp w₀ := by
    have hexp_add : NormedSpace.exp (q + p) = NormedSpace.exp q * NormedSpace.exp p :=
      NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.all q p)
        ((NormedSpace.expSeries_radius_eq_top ℂ RealWiener).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℂ RealWiener).symm ▸ edist_lt_top _ _)
    have hexp_cancel : NormedSpace.exp (-p) * NormedSpace.exp p = 1 := by
      rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.all (-p) p)
          ((NormedSpace.expSeries_radius_eq_top ℂ RealWiener).symm ▸ edist_lt_top _ _)
          ((NormedSpace.expSeries_radius_eq_top ℂ RealWiener).symm ▸ edist_lt_top _ _),
        neg_add_cancel, NormedSpace.exp_zero]
    have hsing_cancel : (DiscreteConvolution.WeightedAddLpOneAlgebra.single (-γ) 1 : RealWiener) *
        DiscreteConvolution.WeightedAddLpOneAlgebra.single γ 1 = 1 := by
      rw [DiscreteConvolution.WeightedAddLpOneAlgebra.single_mul_single, neg_add_cancel, mul_one,
        DiscreteConvolution.WeightedAddLpOneAlgebra.one_def]
    dsimp only [w₀]
    rw [hexp_add, hq]
    dsimp only [v]
    calc a
        = a * (DiscreteConvolution.WeightedAddLpOneAlgebra.single (-γ) 1 *
            DiscreteConvolution.WeightedAddLpOneAlgebra.single γ 1) *
            (NormedSpace.exp (-p) * NormedSpace.exp p) := by
          rw [hsing_cancel, hexp_cancel, mul_one, mul_one]
      _ = DiscreteConvolution.WeightedAddLpOneAlgebra.single γ 1 *
            ((a * DiscreteConvolution.WeightedAddLpOneAlgebra.single (-γ) 1 *
              NormedSpace.exp (-p)) * NormedSpace.exp p) := by ring
  let w₁ : RealWiener :=
    w₀ - DiscreteConvolution.WeightedAddLpOneAlgebra.single 0 (realFourierHom 0 w₀)
  have hw₁_zero : realFourierHom 0 w₁ = 0 := by
    simp [w₁, realFourierHom_single]
  have hw₀_zero_exp : Complex.exp (realFourierHom 0 w₀) = 1 := by
    have h := congrArg (realFourierHom 0) ha_eq
    simpa [h0, realFourierHom_single, realFourierHom_exp] using h.symm
  have hexp_w₁ : ∀ t : ℝ, realFourierHom t a =
      Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) + realFourierHom t w₁) := fun t ↦ by
    have h := congrArg (realFourierHom t) ha_eq
    simp only [map_mul, realFourierHom_single, one_mul, realFourierHom_exp] at h
    have hcomm : Complex.I * (t : ℂ) * (γ : ℂ) = Complex.I * (γ : ℂ) * (t : ℂ) := by ring
    rw [h, hcomm, show realFourierHom t w₁ = realFourierHom t w₀ - realFourierHom 0 w₀ by
        simp [w₁, realFourierHom_single],
      sub_eq_add_neg, ← add_assoc, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      hw₀_zero_exp, inv_one, mul_one]
  have ha_symm : ∀ t : ℝ, star (realFourierHom (-t) a) = realFourierHom t a := fun t ↦ by
    rw [← realFourierHom_conjCoeffReal]
    have hconj_eq : conjCoeffReal a = a := by
      apply DiscreteConvolution.WeightedAddLpOneAlgebra.ext_coeff
      intro x
      rw [conjCoeffReal, DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_ofCoeff]
      exact Complex.conj_eq_iff_im.mpr (hre x)
    rw [hconj_eq]
  have hw₁_symm : ∀ t : ℝ, star (realFourierHom (-t) w₁) = realFourierHom t w₁ := by
    let g₁ : ℝ → ℂ := fun t ↦ Complex.I * (γ : ℂ) * (t : ℂ) + star (realFourierHom (-t) w₁)
    let g₂ : ℝ → ℂ := fun t ↦ Complex.I * (γ : ℂ) * (t : ℂ) + realFourierHom t w₁
    have hg₁_cont : Continuous g₁ :=
      (continuous_const.mul Complex.continuous_ofReal).add
        (continuous_star.comp ((continuous_realFourierHom_left w₁).comp continuous_neg))
    have hg₂_cont : Continuous g₂ :=
      (continuous_const.mul Complex.continuous_ofReal).add (continuous_realFourierHom_left w₁)
    have hg_eq : g₁ = g₂ := by
      refine Complex.isCoveringMap_exp.eq_of_comp_eq hg₁_cont hg₂_cont ?_ 0
        (by simp [g₁, g₂, hw₁_zero])
      ext t
      change Complex.exp (g₁ t) = Complex.exp (g₂ t)
      rw [← hexp_w₁ t, ← ha_symm t, hexp_w₁ (-t), RCLike.star_def, ← Complex.exp_conj]
      congr 1; simp [g₁, Complex.conj_ofReal]
    intro t
    exact add_left_cancel (congr_fun hg_eq t)
  let w : RealWiener := (1 / 2 : ℂ) • (w₁ + conjCoeffReal w₁)
  have hw_eval : ∀ t : ℝ, realFourierHom t w = realFourierHom t w₁ := fun t ↦ by
    simp only [w, map_smul, map_add, realFourierHom_conjCoeffReal, hw₁_symm t, smul_eq_mul]
    ring
  have hw_im : ∀ x : ℝ, (w.coeff x).im = 0 := fun x ↦ by
    have hc : w.coeff x = ((w₁.coeff x).re : ℂ) := by
      simp only [w, DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_smul,
        DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_add, conjCoeffReal,
        DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_ofCoeff]
      change (1 / 2 : ℂ) * (w₁.coeff x + conj (w₁.coeff x)) = ((w₁.coeff x).re : ℂ)
      rw [Complex.add_conj]; push_cast; ring
    rw [hc, Complex.ofReal_im]
  let b : ℝ → ℝ := fun x ↦ if x = 0 then 0 else (w.coeff x).re
  refine ⟨γ, b, by simp [b], ?_, fun t ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) (summable_real_coeff w)
    dsimp [b]; split_ifs
    · rw [abs_zero]; exact norm_nonneg _
    · exact Complex.abs_re_le_norm (w.coeff x)
  · have hterm : ∀ x : ℝ,
        (b x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) =
          w.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - w.coeff x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; simp [b]
      · have hre_w : ((w.coeff x).re : ℂ) = w.coeff x := Complex.ext rfl (hw_im x).symm
        simp [b, hx, hre_w, mul_sub]
    have hs1 : Summable fun x : ℝ ↦ w.coeff x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
      Summable.of_norm <| (summable_real_coeff w).congr fun x ↦ by
        rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) =
          ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hs2 : Summable fun x : ℝ ↦ w.coeff x := (summable_real_coeff w).of_norm
    have h0_apply : realFourierHom 0 w = ∑' x : ℝ, w.coeff x := by simp [realFourierHom_apply]
    rw [tsum_congr hterm, hs1.tsum_sub hs2, ← realFourierHom_apply, ← h0_apply, hw_eval t,
      hw_eval 0, hw₁_zero, sub_zero, ← hexp_w₁ t]

private lemma summable_real_mul_cexp_sub_one {u : ℝ → ℝ} (hu : Summable fun x : ℝ ↦ |u x|)
    (t : ℝ) :
    Summable fun x : ℝ ↦ (u x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (hu.mul_left 2)
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hexp (abs_nonneg _)

private lemma exists_infinitelyDivisible_real_jump {u : ℝ → ℝ} (hu_nn : ∀ x : ℝ, 0 ≤ u x)
    (hu_sum : Summable u) :
    ∃ ρ : Measure ℝ, IsInfinitelyDivisible ρ ∧ ∀ t : ℝ,
      charFun ρ t = Complex.exp (∑' x : ℝ,
        (u x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1)) := by
  set R : ℝ := ∑' x : ℝ, u x
  have hR_nn : 0 ≤ R := tsum_nonneg hu_nn
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · refine ⟨Measure.dirac 0, isInfinitelyDivisible_dirac_zero, fun t ↦ ?_⟩
    have hu_zero : ∀ x : ℝ, u x = 0 := fun x ↦
      le_antisymm (hR0 ▸ hu_sum.le_tsum x fun y _ ↦ hu_nn y) (hu_nn x)
    simp [charFun_dirac, hu_zero]
  · let J := Function.support u
    let : Countable J := hu_sum.countable_support
    let q : J → ℝ := fun j ↦ u j.1 / R
    have hq_nn : ∀ j : J, 0 ≤ q j := fun j ↦ div_nonneg (hu_nn j.1) hR_pos.le
    have htsum_J : (∑' j : J, u j.1) = R := by
      rw [tsum_subtype J u, indicator_support]
    have hq_has : HasSum q 1 := by
      have hdiv : HasSum q ((∑' j : J, u j.1) / R) :=
        (hu_sum.comp_injective Subtype.val_injective).hasSum.div_const R
      rwa [htsum_J, div_self hR_pos.ne'] at hdiv
    let ν : Measure ℝ := Measure.sum fun j : J ↦ ENNReal.ofReal (q j) • Measure.dirac j.1
    have : IsProbabilityMeasure ν := ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hq_nn hq_has.summable,
        hq_has.tsum_eq, ENNReal.ofReal_one]⟩
    refine ⟨TauCeti.Probability.compoundPoissonMeasure R.toNNReal ν,
      isInfinitelyDivisible_compoundPoisson R.toNNReal ν, fun t ↦ ?_⟩
    have hint_ν : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ν :=
      Integrable.of_bound (by fun_prop) 1
        (ae_of_all _ fun _ ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have hcf_ν : charFun ν t =
        ∑' j : J, (q j : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (j.1 : ℂ)) := by
      rw [charFun_apply_real, integral_sum_measure hint_ν]
      refine tsum_congr fun j ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq_nn j),
        Complex.real_smul]
      exact congrArg _ (congrArg Complex.exp (by ring))
    rw [TauCeti.Probability.charFun_compoundPoissonMeasure, Real.coe_toNNReal R hR_pos.le, hcf_ν]
    have hq_c : HasSum (fun j : J ↦ (q j : ℂ)) 1 := by
      simpa using Complex.ofRealCLM.hasSum hq_has
    have hexp_sum : Summable fun j : J ↦
        (q j : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (j.1 : ℂ)) :=
      Summable.of_norm <| hq_has.summable.congr fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq_nn j),
          show Complex.I * (t : ℂ) * (j.1 : ℂ) =
            ((t * j.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    congr 1
    rw [show (∑' j : J, (q j : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (j.1 : ℂ))) - 1 =
          ∑' j : J, (q j : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (j.1 : ℂ)) - 1) by
        simp_rw [mul_sub, mul_one]; rw [hexp_sum.tsum_sub hq_c.summable, hq_c.tsum_eq],
      ← tsum_mul_left]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hterm_J : (∑' j : J, (R : ℂ) *
        ((q j : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (j.1 : ℂ)) - 1))) =
        ∑' j : J, (u j.1 : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (j.1 : ℂ)) - 1) :=
      tsum_congr fun j ↦ by
        dsimp only [q]; rw [Complex.ofReal_div]; field_simp [hRc]
    rw [hterm_J, tsum_subtype J
      (fun x : ℝ ↦ (u x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1))]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ J
    · rw [indicator_of_mem hx]
    · have hux : u x = 0 := Function.notMem_support.mp hx
      simp [indicator_of_notMem hx, hux]

/-- Uniform lower-bound formulation of `\label{fact_disc}`: a discrete distribution function
`F ∈ DFdisc` belongs to `RID` if and only if `∃ c > 0, ∀ t : ℝ, c ≤ ‖cdfCharFun F t‖`. -/
theorem mem_RID_iff_exists_pos_le_norm_cdfCharFun_of_mem_DFdisc {F : ℝ → ℝ} (hF : F ∈ DFdisc) :
    F ∈ RID ↔ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c ≤ ‖cdfCharFun F t‖ := by
  have hF_df : F ∈ DF := (mem_DFdisc_iff.mp hF).1
  refine ⟨fun hF_rid ↦ ?_, fun ⟨c₀, hc₀, hge⟩ ↦ ?_⟩
  · let F_c : ℝ → ℝ := cdf (continuousBernoulliMeasure (1 / 2))
    let : IsProbabilityMeasure (continuousBernoulliMeasure (1 / 2)) :=
      isProbabilityMeasure_continuousBernoulliMeasure (by norm_num)
    have hFc_abs : F_c ∈ DFabs := mem_DFabs_iff.mpr ⟨cdf_mem_DF _, by
      rw [cdfMeasure_cdf, continuousBernoulliMeasure_def]
      exact withDensity_absolutelyContinuous _ _⟩
    exact exists_pos_le_norm_cdfCharFun_of_mem_RID_mix_disc_cont
      ⟨zero_le_one, le_rfl⟩ hF (DFabs_subset_DFcont hFc_abs) (fun x ↦ by ring) hF_rid zero_lt_one
  · obtain ⟨S, _, hp_has, _, hcf_S⟩ := discrete_cdfCharFun_decomp hF
    let μ := cdfMeasure F
    let p_all : ℝ → ℝ := S.indicator fun x ↦ μ.real {x}
    have hp_all_nn : ∀ x : ℝ, 0 ≤ p_all x :=
      fun x ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) x
    have hp_all_has : HasSum p_all 1 := hasSum_subtype_iff_indicator.mp hp_has
    have ha_sum : Summable fun x : ℝ ↦ ‖(p_all x : ℂ)‖ * realUnitWeight x :=
      hp_all_has.summable.congr fun x ↦ by
        rw [realUnitWeight, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp_all_nn x)]
    let a : RealWiener :=
      DiscreteConvolution.WeightedAddLpOneAlgebra.ofCoeff (fun x : ℝ ↦ (p_all x : ℂ)) ha_sum
    have ha_coeff : ∀ x : ℝ, a.coeff x = (p_all x : ℂ) := fun x ↦
      DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_ofCoeff _ ha_sum x
    have ha_eval : ∀ t : ℝ, realFourierHom t a = cdfCharFun F t := fun t ↦ by
      rw [realFourierHom_apply, hcf_S t, tsum_subtype S (fun x ↦
        ((μ.real {x} : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))]
      refine tsum_congr fun x ↦ ?_
      rw [ha_coeff]
      by_cases hx : x ∈ S <;> simp [p_all, hx]
    have ha_re : ∀ x : ℝ, (a.coeff x).im = 0 := fun x ↦ by rw [ha_coeff x, Complex.ofReal_im]
    have ha_0 : realFourierHom 0 a = 1 := by rw [ha_eval 0]; simp [cdfCharFun_apply]
    have ha_ge : ∀ t : ℝ, c₀ ≤ ‖realFourierHom t a‖ := fun t ↦ by rw [ha_eval t]; exact hge t
    obtain ⟨γ, b, _, hb_abs, hb_eval⟩ :=
      exists_drift_and_real_l1_log_of_realWiener ha_re ha_0 hc₀ ha_ge
    let bPos : ℝ → ℝ := fun x ↦ max (b x) 0
    let bNeg : ℝ → ℝ := fun x ↦ max (-b x) 0
    have hbPos_nn : ∀ x : ℝ, 0 ≤ bPos x := fun _ ↦ le_max_right _ _
    have hbNeg_nn : ∀ x : ℝ, 0 ≤ bNeg x := fun _ ↦ le_max_right _ _
    have hbPos_sum : Summable bPos :=
      Summable.of_nonneg_of_le hbPos_nn (fun x ↦ max_le (le_abs_self _) (abs_nonneg _)) hb_abs
    have hbNeg_sum : Summable bNeg :=
      Summable.of_nonneg_of_le hbNeg_nn (fun x ↦ max_le (neg_le_abs _) (abs_nonneg _)) hb_abs
    obtain ⟨ρ₁, hρ₁, hρ₁_cf⟩ := exists_infinitelyDivisible_real_jump hbPos_nn hbPos_sum
    obtain ⟨μ₂, hμ₂, hμ₂_cf⟩ := exists_infinitelyDivisible_real_jump hbNeg_nn hbNeg_sum
    let μ₁ : Measure ℝ := Measure.dirac γ ∗ ρ₁
    have hμ₁ : IsInfinitelyDivisible μ₁ := (isInfinitelyDivisible_dirac_of_module γ).conv hρ₁
    let := hρ₁.isProbabilityMeasure
    let := hμ₂.isProbabilityMeasure
    rw [mem_RID_iff, and_iff_right hF_df, isConvQuasiInfinitelyDivisible_iff]
    refine ⟨inferInstance, μ₁, μ₂, hμ₁, hμ₂, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
    have hsum_b := summable_real_mul_cexp_sub_one hb_abs t
    have hsum_neg := summable_real_mul_cexp_sub_one
      (hbNeg_sum.congr fun x ↦ (abs_of_nonneg (hbNeg_nn x)).symm) t
    have hadd_tsum :
        (∑' x : ℝ, (b x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1)) +
        (∑' x : ℝ, (bNeg x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1)) =
        ∑' x : ℝ, (bPos x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) := by
      rw [← hsum_b.tsum_add hsum_neg]
      refine tsum_congr fun x ↦ ?_
      have hsplit : b x + bNeg x = bPos x := by
        dsimp only [bPos, bNeg]
        rcases le_total 0 (b x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), add_neg_cancel]
      rw [← add_mul, ← Complex.ofReal_add, hsplit]
    have hcf_mu : charFun (cdfMeasure F) t =
        Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) +
          ∑' x : ℝ, (b x : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1)) := by
      rw [← cdfCharFun_apply, ← ha_eval t, hb_eval t]
    have hdirac_cf : charFun (Measure.dirac γ) t =
        Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ)) := by
      rw [charFun_dirac]
      congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [charFun_conv, hcf_mu, hμ₂_cf t, ← Complex.exp_add, add_assoc, hadd_tsum, Complex.exp_add,
      ← hdirac_cf, ← hρ₁_cf t, ← charFun_conv]

/-- **Alexeev–Khartov general discrete criterion for rational-infinite divisibility**
(`\label{fact_disc}`): for `F ∈ DFdisc`, `F ∈ RID` if and only if `inf_{t ∈ ℝ} |f(t)| > 0`. -/
theorem fact_disc {F : ℝ → ℝ} (hF : F ∈ DFdisc) :
    F ∈ RID ↔ 0 < ⨅ t : ℝ, ‖cdfCharFun F t‖ := by
  rw [mem_RID_iff_exists_pos_le_norm_cdfCharFun_of_mem_DFdisc hF, pos_ciInf_norm_cdfCharFun_iff]

end Papers.arxiv_2510_24219
