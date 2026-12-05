module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.RademacherMoments
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Persistence of Excitation for Kronecker Exploration Covariates

This module formalizes the finite-sample and asymptotic persistence-of-excitation guarantees for
Kronecker-product exploration covariates from Sunmook Choi, Yahya Sattar, Yassir Jedra,
Maryam Fazel, and Sarah Dean, *Explore-then-Commit for Nonstationary Linear Bandits with Latent
Dynamics* (`arXiv:2510.16208v1`), under standard Lean axioms:

1. Persistence-of-excitation lower-tail bounds on `λ_min(Ũ)` via `(L + 1)`-strided residue-class
   window decoupling under almost-sure norm bounds (via Matrix Chernoff) and under fourth-moment
   bounds (via one-sided MGF concentration, Markov trace control, and Euclidean sphere nets).
2. The improved `δ`-free covering-factor Rademacher sample-complexity guarantee using `N(p, L, δ)`
   (`peSampleComplexity`), positive definiteness of `Ũ`, and almost-sure asymptotic persistence of
   excitation (`IsPersistentlyExciting`) for infinite Rademacher sequences via Borel–Cantelli.

## Main declarations

* `Papers.arxiv_2510_16208.persistence_of_excitation_bounded`
* `Papers.arxiv_2510_16208.persistence_of_excitation_fourth_moment`
* `Papers.arxiv_2510_16208.persistence_of_excitation_rademacher`
* `Papers.arxiv_2510_16208.ae_isPersistentlyExciting_rademacher`

## Source correspondence

* `supplement.tex` (`arXiv:2510.16208v1`): Section 2.1
  (`\label{supp:subsec:persistence-of-excitation}`, and `\label{supp:eqn:sample-complexity}`).

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2510_16208

/-! ### 1. Residue-Class Window Decoupling and Persistence of Excitation -/

private def peResidueClass (L H r : ℕ) : Finset ℕ :=
  (Icc (L + 1) H).filter fun t ↦ t % (L + 1) = r

private theorem gramUtil_eq_sum_peResidueClass {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) :
    gramUtil L H u = ∑ r ∈ range (L + 1), ∑ t ∈ peResidueClass L H r,
      Matrix.vecMulVec (covariateVec L u t) (covariateVec L u t) := by
  rw [gramUtil_def, ← Finset.sum_fiberwise_of_maps_to
    (fun t _ ↦ mem_range.mpr (Nat.mod_lt t (Nat.succ_pos L)))]; rfl

private theorem sum_card_peResidueClass {L H : ℕ} (hLH : L ≤ H) :
    ∑ r ∈ range (L + 1), ((peResidueClass L H r).card : ℝ) = (H : ℝ) - (L : ℝ) := by
  have hcard : ∑ r ∈ range (L + 1), (peResidueClass L H r).card = (Finset.Icc (L + 1) H).card :=
    (Finset.card_eq_sum_card_fiberwise
      (fun t _ ↦ mem_range.mpr (Nat.mod_lt t (Nat.succ_pos L)))).symm
  have hicc : (Finset.Icc (L + 1) H).card = H - L := by rw [Nat.card_Icc]; omega
  rw [← Nat.cast_sum, hcard, hicc, Nat.cast_sub hLH]

private theorem le_card_peResidueClass {L H r : ℕ} (hr : r < L + 1)
    (hHL : 2 * ((L : ℝ) + 1) ≤ (H : ℝ) - (L : ℝ)) :
    ((H : ℝ) - (L : ℝ)) / (2 * ((L : ℝ) + 1)) ≤ ((peResidueClass L H r).card : ℝ) := by
  have hLH : L ≤ H := le_of_lt (Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ)))
  set q := (H - L) / (L + 1)
  let g : Fin q ↪ ℕ := ⟨fun j ↦ (j.1 + 1) * (L + 1) + r, fun j₁ j₂ h ↦ by
    dsimp at h
    have hm : (j₁.1 + 1) * (L + 1) = (j₂.1 + 1) * (L + 1) := by omega
    have hj := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos L) hm
    exact Fin.ext (by omega)⟩
  have hg (j : Fin q) : g j = (j.1 + 1) * (L + 1) + r := rfl
  have hsub : univ.map g ⊆ peResidueClass L H r := by
    intro t ht; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    rw [peResidueClass, mem_filter, Finset.mem_Icc, hg]
    have hqw : q * (L + 1) ≤ H - L := Nat.div_mul_le_self (H - L) (L + 1)
    have hjw : (j.1 + 1) * (L + 1) ≤ q * (L + 1) := Nat.mul_le_mul_right (L + 1) j.2
    have hlb : L + 1 ≤ (j.1 + 1) * (L + 1) := Nat.le_mul_of_pos_left (L + 1) (Nat.succ_pos j.1)
    have hmod : ((j.1 + 1) * (L + 1) + r) % (L + 1) = r := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    exact ⟨⟨by omega, by omega⟩, hmod⟩
  have hq_le : q ≤ (peResidueClass L H r).card := by simpa using Finset.card_le_card hsub
  have hdiv_lt : H - L < (L + 1) * (q + 1) := by
    have hdiv : (L + 1) * q + (H - L) % (L + 1) = H - L := Nat.div_add_mod (H - L) (L + 1)
    have hmod : (H - L) % (L + 1) < L + 1 := Nat.mod_lt (H - L) (Nat.succ_pos L)
    have hexp : (L + 1) * (q + 1) = (L + 1) * q + (L + 1) := by ring
    omega
  have hreal_lt : (H : ℝ) - (L : ℝ) < ((L : ℝ) + 1) * ((q : ℝ) + 1) := by
    rw [← Nat.cast_sub hLH]; exact_mod_cast hdiv_lt
  have hW_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hq_real : (q : ℝ) ≤ ((peResidueClass L H r).card : ℝ) := by exact_mod_cast hq_le
  have hx_ge : 2 ≤ ((H : ℝ) - (L : ℝ)) / ((L : ℝ) + 1) := (le_div_iff₀ hW_pos).mpr (by linarith)
  have hx_lt : ((H : ℝ) - (L : ℝ)) / ((L : ℝ) + 1) - 1 < (q : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hW_pos]; linarith
  have hhalf : ((H : ℝ) - (L : ℝ)) / (2 * ((L : ℝ) + 1)) =
      (((H : ℝ) - (L : ℝ)) / ((L : ℝ) + 1)) / 2 := by
    have : (L : ℝ) + 1 ≠ 0 := hW_pos.ne'
    field_simp
  linarith

private theorem iIndepFun_covariateVec_peResidueClass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p L H r : ℕ} {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_aem : ∀ s : Fin (H + 1), AEMeasurable (u s.1) μ) :
    iIndepFun (fun (t : peResidueClass L H r) ω ↦ covariateVec L (fun s ↦ u s ω) t.1) μ := by
  let S : peResidueClass L H r → Finset (Fin (H + 1)) := fun t ↦
    univ.filter fun s : Fin (H + 1) ↦ t.1 - L ≤ s.1 ∧ s.1 ≤ t.1
  have hgap : ∀ {a b : ℕ}, a < b → a % (L + 1) = b % (L + 1) → a + (L + 1) ≤ b := by
    intro a b hab hmod
    have ha := Nat.div_add_mod a (L + 1)
    have hb := Nat.div_add_mod b (L + 1)
    rw [hmod] at ha
    have hmul_lt : (L + 1) * (a / (L + 1)) < (L + 1) * (b / (L + 1)) := by omega
    have hdiv_lt : a / (L + 1) < b / (L + 1) := Nat.lt_of_mul_lt_mul_left hmul_lt
    have hsucc : a / (L + 1) + 1 ≤ b / (L + 1) := hdiv_lt
    have hle := Nat.mul_le_mul_left (L + 1) hsucc
    have hexp : (L + 1) * (a / (L + 1) + 1) = (L + 1) * (a / (L + 1)) + (L + 1) := by ring
    omega
  have hdisj : Pairwise (Disjoint on S) := by
    intro t₁ t₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro s hs₁ hs₂
    simp only [S, mem_filter, mem_univ, true_and] at hs₁ hs₂
    have ht₁ := (mem_filter.mp t₁.2).2; have ht₂ := (mem_filter.mp t₂.2).2
    have hval_ne : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have := hgap hlt (ht₁.trans ht₂.symm); omega
    · have := hgap hgt (ht₂.trans ht₁.symm); omega
  have hblocks := hu_indep.finsets_comp hu_aem S hdisj
  let Φ : ∀ t : peResidueClass L H r, (S t → Fin p → ℝ) → (Fin L × Fin p) × Fin p → ℝ :=
    fun t w kba ↦
      have ht_mem : L + 1 ≤ t.1 ∧ t.1 ≤ H := Finset.mem_Icc.mp (mem_filter.mp t.2).1
      let s_lag : Fin (H + 1) := ⟨t.1 - 1 - kba.1.1.1, by omega⟩
      let s_cur : Fin (H + 1) := ⟨t.1, by omega⟩
      w ⟨s_lag, mem_filter.mpr ⟨mem_univ _, by dsimp [s_lag]; have := kba.1.1.2; omega⟩⟩ kba.1.2 *
        w ⟨s_cur, mem_filter.mpr ⟨mem_univ _, by dsimp [s_cur]; omega⟩⟩ kba.2
  have hΦ_meas : ∀ t : peResidueClass L H r, Measurable (Φ t) := fun _ ↦ by
    refine measurable_pi_iff.2 fun kba ↦ ?_
    dsimp only [Φ]
    fun_prop
  exact (hblocks.comp Φ hΦ_meas).congr fun t ↦ Filter.Eventually.of_forall fun ω ↦
    funext fun kba ↦ (covariateVec_apply L (fun s ↦ u s ω) t.1 kba.1.1 kba.1.2 kba.2).symm

private theorem quadForm_vecMulVec_self {d : Type*} [Fintype d] (w x : d → ℝ) :
    quadForm (Matrix.vecMulVec w w) x = (dotProduct x w) ^ 2 := by
  simp only [quadForm_def, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, mul_sum, sq, sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private theorem posSemidef_vecMulVec_self {d : Type*} [Finite d] (v : d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  cases nonempty_fintype d
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, ← quadForm_def, quadForm_vecMulVec_self]
    exact sq_nonneg _

private theorem posSemidef_finsetSum {ι d : Type*} (s : Finset ι) {M : ι → Matrix d d ℝ}
    (h : ∀ i ∈ s, (M i).PosSemidef) : (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

private theorem norm_le_trace_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {V : Matrix d d ℝ} (hV : V.PosSemidef) : ‖V‖ ≤ V.trace := by
  by_cases hV0 : V = 0
  · subst hV0; simp
  · have h := hV.one_le_intrinsicDim_of_ne_zero hV0
    rwa [V.intrinsicDim_def, one_le_div (norm_pos_iff.mpr hV0)] at h

private theorem norm_vecMulVec_self_le {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℝ) :
    ‖Matrix.vecMulVec v v‖ ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
  refine (norm_le_trace_of_posSemidef (posSemidef_vecMulVec_self v)).trans_eq ?_
  rw [PiLp.norm_sq_eq_of_L2, Matrix.trace]
  exact sum_congr rfl fun i _ ↦ by dsimp; simp [Matrix.vecMulVec_apply, sq]

private theorem posSemidef_gramUtil {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) :
    (gramUtil L H u).PosSemidef := by
  rw [gramUtil_def]; exact posSemidef_finsetSum _ fun _ _ ↦ posSemidef_vecMulVec_self _

private theorem measureReal_biUnion_le_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Positive definiteness of any real symmetric matrix whose minimum eigenvalue is strictly
positive. -/
private theorem posDef_of_pos_le_lambdaMin {d : Type*} [Fintype d] [DecidableEq d]
    {G : Matrix d d ℝ} (hG : G.IsSymm) {c : ℝ} (hc : 0 < c) (hle : c ≤ G.lambdaMin) :
    G.PosDef := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hG
  exact hH.posDef_iff_eigenvalues_pos.mpr fun i ↦
    hc.trans_le (hle.trans (hH.lambdaMin_le_eigenvalues i))

/-- Persistence of excitation under almost-surely bounded actions: for independent centered
isotropic actions `u_0, ..., u_H` with `‖u_s‖_2 ≤ β` almost surely, whenever
`16 (β^4 L) (L + 1) (log(2(L + 1)/δ) + p^2 L) ≤ H - L`, we have `λ_min(Ũ) ≥ (H - L) / 4` with
probability at least `1 - δ`. -/
theorem persistence_of_excitation_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {δ β : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_iso : ∀ s ≤ H, IsCenteredIsotropic (u s) μ)
    (hu_bdd : ∀ s ≤ H, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (u s ω)‖ ≤ β)
    (hH_sample : 16 * (β ^ 4 * (L : ℝ)) * ((L : ℝ) + 1) *
      (Real.log (2 * ((L : ℝ) + 1) / δ) + (p : ℝ) ^ 2 * (L : ℝ)) ≤ (H : ℝ) - (L : ℝ)) :
    1 - δ ≤ μ.real {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin} := by
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  set R := β ^ 4 * (L : ℝ)
  have hR_pos : 0 < R := by positivity
  have hR_ge_one : 1 ≤ R := by
    have h0 := (isCenteredIsotropic_def (u 0) μ).mp (hu_iso 0 (Nat.zero_le H))
    have hsum_eq : ∫ ω, (∑ i : Fin p, (u 0 ω i) ^ 2) ∂μ = (p : ℝ) := by
      rw [MeasureTheory.integral_finsetSum univ fun i _ ↦ by simpa only [sq] using (h0.2 i i).1]
      exact (sum_congr rfl fun i _ ↦ by simpa only [sq, ↓reduceIte] using (h0.2 i i).2).trans
        (by simp)
    have hae_le : ∀ᵐ ω ∂μ, ∑ i : Fin p, (u 0 ω i) ^ 2 ≤ β ^ 2 :=
      (hu_bdd 0 (Nat.zero_le H)).mono fun ω hω ↦ by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hω 2
        rwa [PiLp.norm_sq_eq_of_L2, show (∑ i : Fin p, ‖(WithLp.toLp 2 (u 0 ω)) i‖ ^ 2) =
          ∑ i : Fin p, (u 0 ω i) ^ 2 by dsimp; simp [sq_abs]] at hsq
    have hp_le_β2 : (p : ℝ) ≤ β ^ 2 := by
      rw [← hsum_eq]
      exact (integral_mono_ae (MeasureTheory.integrable_finsetSum univ fun i _ ↦ by
        simpa only [sq] using (h0.2 i i).1) (integrable_const _) hae_le).trans_eq (by simp)
    have hβ2 : (1 : ℝ) ≤ β ^ 2 := le_trans (by exact_mod_cast hp) hp_le_β2
    have hβ4 : (1 : ℝ) ≤ β ^ 4 := by nlinarith
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [R]; nlinarith
  have hlog_gt : 0 < Real.log (2 * ((L : ℝ) + 1) / δ) :=
    Real.log_pos ((one_lt_div hδ.1).mpr (by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith [hδ.2]))
  have hd_ge_one : 1 ≤ (p : ℝ) ^ 2 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have h2W : 2 * ((L : ℝ) + 1) ≤ (H : ℝ) - (L : ℝ) := by
    have hW_pos : 0 < (L : ℝ) + 1 := by positivity
    have h1 : 1 ≤ Real.log (2 * ((L : ℝ) + 1) / δ) + (p : ℝ) ^ 2 * (L : ℝ) := by linarith
    have h2 : 16 * ((L : ℝ) + 1) ≤ 16 * R * ((L : ℝ) + 1) := by nlinarith
    nlinarith
  have hLH : L ≤ H := le_of_lt (Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ)))
  have hrate_lb : (1 / 8 : ℝ) ≤ Matrix.chernoffLowerRate (1 / 2) := by
    rw [Matrix.chernoffLowerRate_def]
    have hexp : (2 : ℝ) ≤ Real.exp (3 / 4) := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h3
      linarith
    have hlog2_le : Real.log 2 ≤ 3 / 4 := by
      rw [← Real.log_exp (3 / 4)]; exact Real.log_le_log (by norm_num) hexp
    have hlog_half : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hlog_half]; linarith
  have hu_aem : ∀ s : Fin (H + 1), AEMeasurable (u s.1) μ := fun s ↦
    aemeasurable_pi_iff.2 fun i ↦
      (((isCenteredIsotropic_def (u s.1) μ).mp
        (hu_iso s.1 (Nat.le_of_lt_succ s.2))).1 i).1.aemeasurable
  let Bad : ℕ → Set Ω := fun r ↦
    {ω | (∑ t ∈ peResidueClass L H r,
      Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
        (covariateVec L (fun s ↦ u s ω) t)).lambdaMin ≤ ((peResidueClass L H r).card : ℝ) / 2}
  have hBad_prob : ∀ r ∈ range (L + 1), μ.real (Bad r) ≤ δ / (2 * ((L : ℝ) + 1)) := by
    intro r hr
    let X : peResidueClass L H r → Ω →
        Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ :=
      fun t ω ↦ Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t.1)
        (covariateVec L (fun s ↦ u s ω) t.1)
    have hvmv_cont : Continuous fun v : (Fin L × Fin p) × Fin p → ℝ ↦ Matrix.vecMulVec v v :=
      continuous_matrix fun i j ↦ (continuous_apply i).mul (continuous_apply j)
    have hX_ind : iIndepFun X μ :=
      (iIndepFun_covariateVec_peResidueClass (r := r) hu_indep hu_aem).comp
        (fun _ v ↦ Matrix.vecMulVec v v) fun _ ↦ hvmv_cont.measurable
    have hX_meas : ∀ t : peResidueClass L H r, AEMeasurable (X t) μ := fun t ↦ by
      have ht_mem := Finset.mem_Icc.mp (mem_filter.mp t.2).1
      refine hvmv_cont.measurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun kba ↦ ?_)
      have hcov_eq : (fun ω ↦ covariateVec L (fun s ↦ u s ω) t.1 kba) =
          fun ω ↦ u (t.1 - 1 - kba.1.1.1) ω kba.1.2 * u t.1 ω kba.2 := by
        ext ω; exact covariateVec_apply L (fun s ↦ u s ω) t.1 kba.1.1 kba.1.2 kba.2
      rw [hcov_eq]
      exact ((measurable_pi_apply kba.1.2).comp_aemeasurable
        (hu_aem ⟨t.1 - 1 - kba.1.1.1, by omega⟩)).mul
        ((measurable_pi_apply kba.2).comp_aemeasurable (hu_aem ⟨t.1, by omega⟩))
    have hX_psd : ∀ t ∈ (univ : Finset (peResidueClass L H r)), ∀ᵐ ω ∂μ, (X t ω).PosSemidef :=
      fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ posSemidef_vecMulVec_self _
    have hX_bdd : ∀ t ∈ (univ : Finset (peResidueClass L H r)), ∀ᵐ ω ∂μ, ‖X t ω‖ ≤ R := by
      intro t _
      have ht_mem := Finset.mem_Icc.mp (mem_filter.mp t.2).1
      filter_upwards [ae_all_iff.2 fun k : Fin L ↦ hu_bdd (t.1 - 1 - k.1) (by omega),
        hu_bdd t.1 ht_mem.2] with ω hω_lag hω_cur
      refine (norm_vecMulVec_self_le _).trans ?_
      have hsq : ‖WithLp.toLp 2 (covariateVec L (fun s ↦ u s ω) t.1)‖ ^ 2 =
          ∑ k : Fin L, ‖WithLp.toLp 2 (u (t.1 - 1 - k.1) ω)‖ ^ 2 *
            ‖WithLp.toLp 2 (u t.1 ω)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, sum_mul]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
        dsimp; simp only [sq_abs, covariateVec_apply]; ring
      rw [hsq]
      exact (sum_le_sum fun k _ ↦ mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hω_lag k) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hω_cur 2) (sq_nonneg _) (sq_nonneg _)).trans_eq
        (by simp [R]; ring)
    have hμ_min : ((peResidueClass L H r).card : ℝ) ≤
        (∑ t ∈ (univ : Finset (peResidueClass L H r)), ∫ ω, X t ω ∂μ).lambdaMin := by
      have hmean : ∀ t : peResidueClass L H r, ∫ ω, X t ω ∂μ = 1 := fun t ↦ by
        have ht_mem := Finset.mem_Icc.mp (mem_filter.mp t.2).1
        exact (covariateVec_centered_isotropic hu_indep hu_iso (by omega) ht_mem.2).2.2
      simp_rw [hmean]
      have hsum1 : (∑ _t : peResidueClass L H r,
          (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)) =
          ((peResidueClass L H r).card : ℝ) • 1 := by
        ext i j; simp
      rw [hsum1, Matrix.isSymm_one.lambdaMin_smul (Nat.cast_nonneg _), Matrix.lambdaMin_one,
        mul_one]
    have hchern := Matrix.matrix_chernoff_lambdaMin_le hX_ind hX_meas hX_psd hR_pos hX_bdd
      hμ_min (δ := 1 / 2) (by norm_num) (by norm_num)
    have hset_eq : {ω | (∑ t ∈ (univ : Finset (peResidueClass L H r)), X t ω).lambdaMin ≤
        (1 - 1 / 2 : ℝ) * ((peResidueClass L H r).card : ℝ)} = Bad r := by
      ext ω
      have hsum_att : ∑ t ∈ (univ : Finset (peResidueClass L H r)), X t ω =
          ∑ t ∈ peResidueClass L H r,
            Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
              (covariateVec L (fun s ↦ u s ω) t) := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (peResidueClass L H r) fun t ↦
          Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t) (covariateVec L (fun s ↦ u s ω) t)
      simp only [Bad, Set.mem_ofPred_eq]
      rw [hsum_att, show (1 - 1 / 2 : ℝ) * ((peResidueClass L H r).card : ℝ) =
        ((peResidueClass L H r).card : ℝ) / 2 by ring]
    rw [hset_eq] at hchern; refine hchern.trans ?_
    have hcard_d : (Fintype.card ((Fin L × Fin p) × Fin p) : ℝ) = (p : ℝ) ^ 2 * (L : ℝ) := by
      simp [Fintype.card_prod]; ring
    have hcard_Tr := le_card_peResidueClass (mem_range.mp hr) h2W
    have hexp_le : -(((peResidueClass L H r).card : ℝ) / R) * Matrix.chernoffLowerRate (1 / 2) ≤
        -(Real.log (2 * ((L : ℝ) + 1) / δ) + (p : ℝ) ^ 2 * (L : ℝ)) := by
      have h1 : 8 * R * (Real.log (2 * ((L : ℝ) + 1) / δ) + (p : ℝ) ^ 2 * (L : ℝ)) ≤
          ((peResidueClass L H r).card : ℝ) :=
        ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hcard_Tr
      have h2 : Real.log (2 * ((L : ℝ) + 1) / δ) + (p : ℝ) ^ 2 * (L : ℝ) ≤
          (((peResidueClass L H r).card : ℝ) / R) * (1 / 8) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      linarith [mul_le_mul_of_nonneg_left hrate_lb
        (div_nonneg (Nat.cast_nonneg _) hR_pos.le :
          0 ≤ ((peResidueClass L H r).card : ℝ) / R)]
    rw [hcard_d]
    have hd_le_exp : (p : ℝ) ^ 2 * (L : ℝ) ≤ Real.exp ((p : ℝ) ^ 2 * (L : ℝ)) := by
      linarith [Real.add_one_le_exp ((p : ℝ) ^ 2 * (L : ℝ))]
    calc (p : ℝ) ^ 2 * (L : ℝ) *
            Real.exp (-(((peResidueClass L H r).card : ℝ) / R) * Matrix.chernoffLowerRate (1 / 2))
        ≤ Real.exp ((p : ℝ) ^ 2 * (L : ℝ)) *
            Real.exp (-(Real.log (2 * ((L : ℝ) + 1) / δ) + (p : ℝ) ^ 2 * (L : ℝ))) :=
          mul_le_mul hd_le_exp (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-Real.log (2 * ((L : ℝ) + 1) / δ)) := by rw [← Real.exp_add]; congr 1; ring
      _ = δ / (2 * ((L : ℝ) + 1)) := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1), inv_div]
  set Good := {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin}
  have hcompl_sub : Goodᶜ ⊆ ⋃ r ∈ range (L + 1), Bad r := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
    apply hω
    change ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin
    have hsum_loew : (∑ r ∈ range (L + 1), (((peResidueClass L H r).card : ℝ) / 2) •
        (1 : Matrix _ _ ℝ)) ≤ gramUtil L H (fun s ↦ u s ω) := by
      rw [gramUtil_eq_sum_peResidueClass]; refine Finset.sum_le_sum fun r hr ↦ ?_
      have hpsd_r := posSemidef_finsetSum (peResidueClass L H r) fun t _ ↦
        posSemidef_vecMulVec_self (covariateVec L (fun s ↦ u s ω) t)
      exact (hpsd_r.isHermitian.le_lambdaMin_iff_smul_one_le _).mp (le_of_not_ge (hnot r hr))
    rw [← sum_smul, ← sum_div, sum_card_peResidueClass hLH] at hsum_loew
    have hquarter : (((H : ℝ) - (L : ℝ)) / 4) •
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) ≤
        (((H : ℝ) - (L : ℝ)) / 2) •
          (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by linarith)
    exact ((posSemidef_gramUtil L H _).isHermitian.le_lambdaMin_iff_smul_one_le _).mpr
      (hquarter.trans hsum_loew)
  have hcompl_le : μ.real Goodᶜ ≤ δ := by
    calc μ.real Goodᶜ
        ≤ μ.real (⋃ r ∈ range (L + 1), Bad r) :=
            measureReal_mono hcompl_sub (measure_ne_top μ _)
      _ ≤ ∑ r ∈ range (L + 1), μ.real (Bad r) := measureReal_biUnion_le_sum _ _
      _ ≤ ∑ _r ∈ range (L + 1), (δ / (2 * ((L : ℝ) + 1))) := sum_le_sum hBad_prob
      _ = δ / 2 := by
          simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have : ((L : ℝ) + 1) ≠ 0 := by positivity
          field_simp
      _ ≤ δ := by linarith [hδ.1]
  have huniv : (1 : ℝ) ≤ μ.real Good + μ.real Goodᶜ := by
    have h := measureReal_union_le (μ := μ) Good Goodᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  linarith

/-! ### 2. Fourth-Moment Concentration and Sphere-Net Persistence of Excitation -/

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (1 - x)]
  have hexp_lb : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ Real.exp x * (1 - x + x ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (x ^ 2)] : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2)).trans
      (mul_le_mul_of_nonneg_right hexp_lb hpos.le)
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-x)).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul

private theorem prob_sum_le_half_of_fourth_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} (hY_ind : iIndepFun Y μ)
    (hY_nn : ∀ i ω, 0 ≤ Y i ω) (hY_int1 : ∀ i, Integrable (Y i) μ)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 1) {m4 : ℝ} (hm4 : 0 < m4)
    (hY_int2 : ∀ i, Integrable (fun ω ↦ (Y i ω) ^ 2) μ)
    (hY_m2 : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ m4) :
    μ.real {ω | ∑ i : ι, Y i ω ≤ (Fintype.card ι : ℝ) / 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) / (8 * m4)) := by
  set θ := 1 / (2 * m4)
  have hθ : 0 < θ := by positivity
  let Z : ι → Ω → ℝ := fun i ω ↦ Real.exp ((-θ) * Y i ω)
  have hZ_ind : iIndepFun Z μ := hY_ind.comp (fun _ y ↦ Real.exp ((-θ) * y))
    fun _ ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hZ_bdd : ∀ i ω, 0 ≤ Z i ω ∧ Z i ω ≤ 1 := fun i ω ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (hY_nn i ω))⟩
  have hZ_int : ∀ i, Integrable (Z i) μ := fun i ↦
    Integrable.of_bound
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable
        (hY_int1 i).aemeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_bdd i ω).1]; exact (hZ_bdd i ω).2)
  have hZ_mgf : ∀ i, ∫ ω, Z i ω ∂μ ≤ Real.exp (-3 / (8 * m4)) := fun i ↦ by
    have hpt : ∀ ω, Z i ω ≤ (1 - θ * Y i ω) + (θ ^ 2 / 2) * (Y i ω) ^ 2 := fun ω ↦ by
      have h := exp_neg_le_quadratic (mul_nonneg hθ.le (hY_nn i ω))
      dsimp [Z]; ring_nf at h ⊢; exact h
    have hi_lin : Integrable (fun ω ↦ 1 - θ * Y i ω) μ :=
      (integrable_const (1 : ℝ)).sub ((hY_int1 i).const_mul θ)
    have hi_quad : Integrable (fun ω ↦ (θ ^ 2 / 2) * (Y i ω) ^ 2) μ :=
      (hY_int2 i).const_mul (θ ^ 2 / 2)
    have hle := integral_mono (hZ_int i) (hi_lin.add hi_quad) hpt
    have hrhs_val : ∫ ω, ((1 - θ * Y i ω) + (θ ^ 2 / 2) * (Y i ω) ^ 2) ∂μ =
        (1 - θ) + (θ ^ 2 / 2) * ∫ ω, (Y i ω) ^ 2 ∂μ := by
      rw [integral_add hi_lin hi_quad,
        integral_sub (integrable_const (1 : ℝ)) ((hY_int1 i).const_mul θ),
        integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
        integral_const_mul, hY_mean i, mul_one]
    dsimp only [Pi.add_apply] at hle
    rw [hrhs_val] at hle
    have hm2_le := mul_le_mul_of_nonneg_left (hY_m2 i) (by positivity : 0 ≤ θ ^ 2 / 2)
    have hlin : 1 - θ + (θ ^ 2 / 2) * m4 = 1 - 3 / (8 * m4) := by simp only [θ]; field_simp; ring
    have hexp_ub : 1 - 3 / (8 * m4) ≤ Real.exp (-3 / (8 * m4)) := by
      rw [neg_div]; linarith [Real.add_one_le_exp (-(3 / (8 * m4)))]
    linarith
  have hprod_int : Integrable (fun ω ↦ ∏ i : ι, Z i ω) μ := by
    classical
    have haux : ∀ s : Finset ι, Integrable (fun ω ↦ ∏ i ∈ s, Z i ω) μ := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [prod_insert ha]
        have hfin := hZ_ind.indepFun_finset₀ ({a} : Finset ι) s
          (Finset.disjoint_singleton_left.mpr ha) fun i ↦ (hZ_int i).aemeasurable
        have hind_as : IndepFun (Z a) (fun ω ↦ ∏ i ∈ s, Z i ω) μ :=
          (hfin.comp (measurable_pi_apply ⟨a, mem_singleton_self a⟩)
            (continuous_finsetProd s.attach fun i _ ↦ continuous_apply i).measurable).congr
            (Filter.Eventually.of_forall fun _ ↦ rfl)
            (Filter.Eventually.of_forall fun ω ↦ Finset.prod_attach s fun i ↦ Z i ω)
        exact hind_as.integrable_mul (hZ_int a) ih
    exact haux univ
  have hprod_eq := hZ_ind.integral_fun_prod_eq_prod_integral fun i ↦ (hZ_int i).aestronglyMeasurable
  have hprod_le : ∫ ω, (∏ i : ι, Z i ω) ∂μ ≤
      Real.exp (-(Fintype.card ι : ℝ) * (3 / (8 * m4))) := by
    rw [hprod_eq]
    have hple : ∀ s : Finset ι, ∏ i ∈ s, (∫ ω, Z i ω ∂μ) ≤
        ∏ _i ∈ s, Real.exp (-3 / (8 * m4)) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha, prod_insert ha]
        exact mul_le_mul (hZ_mgf a) ih
          (Finset.prod_nonneg fun i _ ↦ integral_nonneg fun ω ↦ by dsimp; exact (hZ_bdd i ω).1)
          (Real.exp_pos _).le
    refine (hple univ).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nsmul, nsmul_eq_mul]; ring_nf
  let f : Ω → ℝ := fun ω ↦ ∏ i : ι, Z i ω
  have hsub : {ω | ∑ i : ι, Y i ω ≤ (Fintype.card ι : ℝ) / 2} ⊆
      {ω | Real.exp (-θ * ((Fintype.card ι : ℝ) / 2)) ≤ f ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    change Real.exp (-θ * ((Fintype.card ι : ℝ) / 2)) ≤ ∏ i : ι, Real.exp ((-θ) * Y i ω)
    rw [← Real.exp_sum, ← mul_sum]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmarkov := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
    (Real.exp_pos _).le).trans (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun i _ ↦ (hZ_bdd i ω).1)
      hprod_int (Real.exp (-θ * ((Fintype.card ι : ℝ) / 2))))
  have hdiv := (le_div_iff₀' (Real.exp_pos (-θ * ((Fintype.card ι : ℝ) / 2)))).mpr
    (hmarkov.trans hprod_le)
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]; congr 1; simp only [θ]; field_simp; ring

private theorem lambdaMin_ge_of_sphere_cover {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ} (hG : G.PosSemidef) {η : ℝ≥0} {N : Finset (EuclideanSpace ℝ d)}
    (hN_sph : (N : Set (EuclideanSpace ℝ d)) ⊆ sphere 0 1)
    (hN_cov : IsCover η (sphere (0 : EuclideanSpace ℝ d) 1) (N : Set (EuclideanSpace ℝ d)))
    {α : ℝ} (hN_lb : ∀ v ∈ N, α ≤ quadForm G v.ofLp) :
    α - ‖G‖ * (η : ℝ) ^ 2 ≤ G.lambdaMin := by
  have hH := hG.isHermitian
  have hS := Matrix.isHermitian_iff_isSymm.mp hH
  obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMin
  set x₀ : EuclideanSpace ℝ d := hH.eigenvectorBasis i
  have hx₀_norm : ‖x₀‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hx₀_sph : x₀ ∈ sphere (0 : EuclideanSpace ℝ d) 1 := by simp [hx₀_norm]
  have hmem := Metric.isCover_iff_subset_iUnion_closedBall.mp hN_cov hx₀_sph
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hmem
  obtain ⟨v, hvN, hv_dist⟩ := hmem
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sph hvN)
  set Δ : EuclideanSpace ℝ d := v - x₀
  have hΔ_norm : ‖Δ‖ ≤ η := by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hv_dist; exact hv_dist
  have hv_split : v = x₀ + Δ := by simp [Δ]
  have hinner_id : 2 * dotProduct x₀.ofLp Δ.ofLp = -‖Δ‖ ^ 2 := by
    have hsq := norm_add_sq_real x₀ Δ
    rw [← hv_split, hv_norm, hx₀_norm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at hsq
    linarith
  have heig : G.mulVec x₀.ofLp = G.lambdaMin • x₀.ofLp := by
    simpa only [RCLike.real_smul_eq_coe_smul, hi] using hH.mulVec_eigenvectorBasis i
  have hx₀_dot : dotProduct x₀.ofLp x₀.ofLp = 1 := by
    have h1 : ‖x₀‖ ^ 2 = 1 := by rw [hx₀_norm, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    simpa only [sq, dotProduct] using h1
  have hquad_v : quadForm G v.ofLp = G.lambdaMin * (1 - ‖Δ‖ ^ 2) + quadForm G Δ.ofLp := by
    have hvf : v.ofLp = x₀.ofLp + Δ.ofLp := by simp [Δ]
    rw [quadForm_def, hvf, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsym_cross : dotProduct x₀.ofLp (G.mulVec Δ.ofLp) =
        dotProduct Δ.ofLp (G.mulVec x₀.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
      rw [show G k j = G j k from (congrFun (congrFun hS.eq k) j).symm]
      ring
    rw [hsym_cross, heig, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hx₀_dot, ← quadForm_def, dotProduct_comm Δ.ofLp x₀.ofLp]
    have hd : dotProduct x₀.ofLp Δ.ofLp = -‖Δ‖ ^ 2 / 2 := by linarith [hinner_id]
    rw [hd]; ring
  have hquad_Δ : quadForm G Δ.ofLp ≤ ‖G‖ * (η : ℝ) ^ 2 := by
    have hle_op : G ≤ ‖G‖ • (1 : Matrix d d ℝ) :=
      (hS.lambdaMax_le_iff_le_smul_one ‖G‖).mp hG.lambdaMax_eq_norm.le
    have hq := (Matrix.le_iff.mp hle_op).re_dotProduct_nonneg Δ.ofLp
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg,
      ← quadForm_def] at hq
    have hΔ_dot : dotProduct Δ.ofLp Δ.ofLp = ‖Δ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq, dotProduct]
    rw [hΔ_dot] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2)
      (norm_nonneg G))
  have hlmin_nn := hG.lambdaMin_nonneg
  have h1 : G.lambdaMin * (1 - ‖Δ‖ ^ 2) ≤ G.lambdaMin := by nlinarith [sq_nonneg ‖Δ‖]
  linarith [hN_lb v hvN]

private theorem quadForm_covariateVec_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p L H t : ℕ} {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_iso : ∀ s ≤ H, IsCenteredIsotropic (u s) μ) (htL : L ≤ t) (htH : t ≤ H)
    (v : (Fin L × Fin p) × Fin p → ℝ) :
    Integrable (fun ω ↦ (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 2) μ ∧
      ∫ ω, (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 2 ∂μ = ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hiso := (covariateVec_centered_isotropic hu_indep hu_iso htL htH).2
  let qLin : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ quadForm M v
      map_add' := fun M₁ M₂ ↦ quadForm_add_left M₁ M₂ v
      map_smul' := fun c M ↦ by simp [quadForm_def, Matrix.smul_mulVec, dotProduct_smul] }
  let qCLM := qLin.toContinuousLinearMap
  have hfn : (fun ω ↦ (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 2) =
      fun ω ↦ qCLM (Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
        (covariateVec L (fun s ↦ u s ω) t)) := by
    ext ω
    simp only [qCLM, LinearMap.coe_toContinuousLinearMap', qLin, LinearMap.coe_mk, AddHom.coe_mk,
      quadForm_vecMulVec_self]
  rw [hfn]
  refine ⟨qCLM.integrable_comp hiso.1, ?_⟩
  rw [qCLM.integral_comp_comm hiso.1, hiso.2]
  simp only [qCLM, LinearMap.coe_toContinuousLinearMap', qLin, LinearMap.coe_mk, AddHom.coe_mk,
    quadForm_def, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2, dotProduct]
  exact sum_congr rfl fun _ _ ↦ by dsimp; simp [sq]

private theorem persistence_of_excitation_net_core {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {δ m4 K δ_norm : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hm4 : 0 < m4) {η : ℝ≥0} (hη : η ≠ 0)
    {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_iso : ∀ s ≤ H, IsCenteredIsotropic (u s) μ)
    (hm4_bdd : ∀ t ∈ Finset.Icc (L + 1) H, ∀ v : (Fin L × Fin p) × Fin p → ℝ,
      ‖WithLp.toLp 2 v‖ = 1 →
        Integrable (fun ω ↦ (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4) μ ∧
        ∫ ω, (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4 ∂μ ≤ m4)
    (hnorm_prob : μ.real {ω | K < ‖gramUtil L H (fun s ↦ u s ω)‖} ≤ δ_norm)
    (hKη : K * (η : ℝ) ^ 2 ≤ ((H : ℝ) - (L : ℝ)) / 4)
    (hH_sample : 32 * m4 * ((L : ℝ) + 1) *
      (Real.log (2 * ((L : ℝ) + 1) / δ) +
        (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 2 / (η : ℝ))) ≤ (H : ℝ) - (L : ℝ)) :
    μ.real {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin}ᶜ ≤
      δ_norm + δ / 2 := by
  classical
  let idx₀ : (Fin L × Fin p) × Fin p := ((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨idx₀⟩
  set d := (p : ℝ) ^ 2 * (L : ℝ)
  have hlog_gt : 0 < Real.log (2 * ((L : ℝ) + 1) / δ) :=
    Real.log_pos ((one_lt_div hδ.1).mpr (by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith [hδ.2]))
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hη)
  have hlog_cov_nn : 0 ≤ d * Real.log (1 + 2 / (η : ℝ)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_pos zero_lt_two hη_pos]))
  have hHL_pos : 0 < (H : ℝ) - (L : ℝ) := by
    have : 0 < 32 * m4 * ((L : ℝ) + 1) * (Real.log (2 * ((L : ℝ) + 1) / δ) +
        d * Real.log (1 + 2 / (η : ℝ))) := mul_pos (by positivity) (by linarith)
    linarith
  have hLH_lt : L < H := Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ))
  have hm4_ge_one : 1 ≤ m4 := by
    let e₀ : (Fin L × Fin p) × Fin p → ℝ := Pi.single idx₀ 1
    have he₀_norm : ‖WithLp.toLp 2 e₀‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 e₀‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]; dsimp; simp [e₀, Pi.single_apply]
      nlinarith [norm_nonneg (WithLp.toLp 2 e₀)]
    have hm2 := quadForm_covariateVec_second_moment hu_indep hu_iso (by omega : L ≤ L + 1)
      hLH_lt e₀
    have hm4_e₀ := hm4_bdd (L + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hLH_lt⟩) e₀ he₀_norm
    have hpt : ∀ ω, 2 * (dotProduct e₀ (covariateVec L (fun s ↦ u s ω) (L + 1))) ^ 2 - 1 ≤
        (dotProduct e₀ (covariateVec L (fun s ↦ u s ω) (L + 1))) ^ 4 := fun ω ↦ by
      nlinarith [sq_nonneg ((dotProduct e₀ (covariateVec L (fun s ↦ u s ω) (L + 1))) ^ 2 - 1)]
    have hle := integral_mono ((hm2.1.const_mul 2).sub (integrable_const 1)) hm4_e₀.1 hpt
    dsimp only [Pi.sub_apply] at hle
    rw [integral_sub (hm2.1.const_mul 2) (integrable_const 1), integral_const_mul, hm2.2,
      he₀_norm, integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
    linarith [hm4_e₀.2]
  have hlog4 : 1 ≤ Real.log (2 * ((L : ℝ) + 1) / δ) := by
    have hn : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have hn2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hmul : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
        mul_le_mul hn hn (by norm_num) (Real.exp_pos _).le
      rwa [← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring,
        show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by ring] at hmul
    have he4 : Real.exp 1 ≤ 4 := by
      have hmul := mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ 4 * Real.exp 1)
      rwa [show 4 * Real.exp 1 * (1 / 4) = Real.exp 1 by ring,
        mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    have hexp1 : Real.exp 1 ≤ 2 * ((L : ℝ) + 1) / δ := by
      rw [le_div_iff₀ hδ.1]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith [hδ.2, Real.exp_pos 1]
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1
  have h2W : 2 * ((L : ℝ) + 1) ≤ (H : ℝ) - (L : ℝ) := by
    have hW_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h1 : 1 ≤ Real.log (2 * ((L : ℝ) + 1) / δ) + d * Real.log (1 + 2 / (η : ℝ)) := by linarith
    have h2 : 32 * ((L : ℝ) + 1) ≤ 32 * m4 * ((L : ℝ) + 1) := by nlinarith
    nlinarith
  obtain ⟨N, hN_sph, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ ((Fin L × Fin p) × Fin p)) hη
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ ((Fin L × Fin p) × Fin p)) = L * p * p := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hd_cast : ((L * p * p : ℕ) : ℝ) = d := by push_cast; ring
  have hN_card_exp : (N.card : ℝ) ≤ Real.exp (d * Real.log (1 + 2 / (η : ℝ))) := by
    rw [hfinrank] at hN_card
    refine hN_card.trans_eq ?_
    have hbase : 0 < 1 + 2 / (η : ℝ) := by positivity
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase, hd_cast, mul_comm]
  have hu_aem : ∀ s : Fin (H + 1), AEMeasurable (u s.1) μ := fun s ↦
    aemeasurable_pi_iff.2 fun i ↦
      (((isCenteredIsotropic_def (u s.1) μ).mp
        (hu_iso s.1 (Nat.le_of_lt_succ s.2))).1 i).1.aemeasurable
  let BadRV : ℕ × EuclideanSpace ℝ ((Fin L × Fin p) × Fin p) → Set Ω := fun rv ↦
    {ω | ∑ t ∈ peResidueClass L H rv.1,
      (dotProduct rv.2.ofLp (covariateVec L (fun s ↦ u s ω) t)) ^ 2 ≤
        ((peResidueClass L H rv.1).card : ℝ) / 2}
  set B_tot := Real.log (2 * ((L : ℝ) + 1) / δ) + d * Real.log (1 + 2 / (η : ℝ))
  have hBadRV_prob : ∀ rv ∈ (range (L + 1)) ×ˢ N, μ.real (BadRV rv) ≤ Real.exp (-B_tot) := by
    rintro ⟨r, v⟩ hrv
    rcases mem_product.mp hrv with ⟨hr, hvN⟩
    have hv_unit : ‖WithLp.toLp 2 v.ofLp‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sph hvN)
    let Y : peResidueClass L H r → Ω → ℝ :=
      fun t ω ↦ (dotProduct v.ofLp (covariateVec L (fun s ↦ u s ω) t.1)) ^ 2
    have hY_ind : iIndepFun Y μ :=
      (iIndepFun_covariateVec_peResidueClass (r := r) hu_indep hu_aem).comp
        (fun _ w ↦ (dotProduct v.ofLp w) ^ 2)
        fun _ ↦ by dsimp only [dotProduct]; fun_prop
    have hY_m2 : ∀ t : peResidueClass L H r,
        Integrable (Y t) μ ∧ ∫ ω, Y t ω ∂μ = 1 ∧
        Integrable (fun ω ↦ (Y t ω) ^ 2) μ ∧ ∫ ω, (Y t ω) ^ 2 ∂μ ≤ m4 := fun t ↦ by
      have ht_mem := Finset.mem_Icc.mp (mem_filter.mp t.2).1
      have hm2 := quadForm_covariateVec_second_moment hu_indep hu_iso (by omega) ht_mem.2 v.ofLp
      have hm4_t := hm4_bdd t.1 (mem_filter.mp t.2).1 v.ofLp hv_unit
      have hY2_eq : (fun ω ↦ (Y t ω) ^ 2) =
          fun ω ↦ (dotProduct v.ofLp (covariateVec L (fun s ↦ u s ω) t.1)) ^ 4 := by
        ext ω; dsimp [Y]; ring
      rw [hv_unit, one_pow] at hm2
      exact ⟨hm2.1, hm2.2, hY2_eq ▸ hm4_t.1, hY2_eq ▸ hm4_t.2⟩
    have hp_conc := prob_sum_le_half_of_fourth_moment hY_ind (fun _ _ ↦ sq_nonneg _)
      (fun t ↦ (hY_m2 t).1) (fun t ↦ (hY_m2 t).2.1) hm4 (fun t ↦ (hY_m2 t).2.2.1)
      (fun t ↦ (hY_m2 t).2.2.2)
    have hset_eq : {ω | ∑ t : peResidueClass L H r, Y t ω ≤
        (Fintype.card (peResidueClass L H r) : ℝ) / 2} = BadRV (r, v) := by
      ext ω; simp only [BadRV, Y, Fintype.card_coe, Set.mem_ofPred_eq]
      rw [Finset.univ_eq_attach, Finset.sum_attach (peResidueClass L H r)
        (fun t ↦ (dotProduct v.ofLp (covariateVec L (fun s ↦ u s ω) t)) ^ 2)]
    rw [hset_eq, Fintype.card_coe] at hp_conc
    refine hp_conc.trans (Real.exp_le_exp.mpr ?_)
    have hcard_Tr := le_card_peResidueClass (mem_range.mp hr) h2W
    have h16 : 16 * m4 * B_tot ≤ ((peResidueClass L H r).card : ℝ) :=
      ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hcard_Tr
    have hdiv : 2 * B_tot ≤ ((peResidueClass L H r).card : ℝ) / (8 * m4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hB_pos : 0 < B_tot := by linarith
    rw [neg_div]; linarith
  let NormBad : Set Ω := {ω | K < ‖gramUtil L H (fun s ↦ u s ω)‖}
  set Good := {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin}
  have hcompl_sub : Goodᶜ ⊆ NormBad ∪ ⋃ rv ∈ (range (L + 1)) ×ˢ N, BadRV rv := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, not_or, not_exists, not_and] at hnot
    rcases hnot with ⟨hnorm_le, hrv_ok⟩
    have hK_ge : ‖gramUtil L H (fun s ↦ u s ω)‖ ≤ K := le_of_not_gt hnorm_le
    apply hω
    change ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin
    have hN_lb : ∀ v ∈ N,
        ((H : ℝ) - (L : ℝ)) / 2 ≤ quadForm (gramUtil L H (fun s ↦ u s ω)) v.ofLp := by
      intro v hvN
      have hquad_sum : quadForm (gramUtil L H (fun s ↦ u s ω)) v.ofLp =
          ∑ r ∈ range (L + 1), ∑ t ∈ peResidueClass L H r,
            (dotProduct v.ofLp (covariateVec L (fun s ↦ u s ω) t)) ^ 2 := by
        have hmv : ∀ (s : Finset ℕ)
            (M : ℕ → Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) x,
            quadForm (∑ i ∈ s, M i) x = ∑ i ∈ s, quadForm (M i) x := by
          intro s M x; induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih => rw [sum_insert ha, quadForm_add_left, ih, sum_insert ha]
        rw [gramUtil_eq_sum_peResidueClass, hmv]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [hmv]
        exact sum_congr rfl fun t _ ↦ quadForm_vecMulVec_self _ _
      rw [hquad_sum, ← sum_card_peResidueClass hLH_lt.le, sum_div]
      exact sum_le_sum fun r hr ↦ le_of_not_ge (hrv_ok (r, v) (mem_product.mpr ⟨hr, hvN⟩))
    have hcov_lb := lambdaMin_ge_of_sphere_cover (posSemidef_gramUtil L H _) hN_sph hN_cov hN_lb
    have herr : ‖gramUtil L H (fun s ↦ u s ω)‖ * (η : ℝ) ^ 2 ≤ ((H : ℝ) - (L : ℝ)) / 4 :=
      (mul_le_mul_of_nonneg_right hK_ge (sq_nonneg _)).trans hKη
    linarith
  have hunion_prob : μ.real (⋃ rv ∈ (range (L + 1)) ×ˢ N, BadRV rv) ≤ δ / 2 := by
    calc μ.real (⋃ rv ∈ (range (L + 1)) ×ˢ N, BadRV rv)
        ≤ ∑ rv ∈ (range (L + 1)) ×ˢ N, μ.real (BadRV rv) := measureReal_biUnion_le_sum _ _
      _ ≤ ∑ _rv ∈ (range (L + 1)) ×ˢ N, Real.exp (-B_tot) := sum_le_sum hBadRV_prob
      _ = (((L : ℝ) + 1) * (N.card : ℝ)) * Real.exp (-B_tot) := by
          simp only [sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
      _ ≤ (((L : ℝ) + 1) * Real.exp (d * Real.log (1 + 2 / (η : ℝ)))) * Real.exp (-B_tot) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN_card_exp (by positivity)) (Real.exp_pos _).le
      _ = ((L : ℝ) + 1) * Real.exp (-Real.log (2 * ((L : ℝ) + 1) / δ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [B_tot]; ring
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1), inv_div]
          have : ((L : ℝ) + 1) ≠ 0 := by positivity
          field_simp
  calc μ.real Goodᶜ
      ≤ μ.real (NormBad ∪ ⋃ rv ∈ (range (L + 1)) ×ˢ N, BadRV rv) :=
          measureReal_mono hcompl_sub (measure_ne_top μ _)
    _ ≤ μ.real NormBad + μ.real (⋃ rv ∈ (range (L + 1)) ×ˢ N, BadRV rv) :=
        measureReal_union_le _ _
    _ ≤ δ_norm + δ / 2 := add_le_add hnorm_prob hunion_prob

/-- Persistence of excitation under bounded fourth moments: for independent centered isotropic
actions `u_0, ..., u_H` whose Kronecker covariates `ũ_t` have fourth moment bounded by `m4` on the
unit sphere, whenever
`32 m_4 (L + 1) (log(2(L + 1)/δ) + p^2 L log(1 + 16 p^2 L / δ)) ≤ H - L`, we have
`λ_min(Ũ) ≥ (H - L) / 4` with probability at least `1 - δ`. -/
theorem persistence_of_excitation_fourth_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {δ m4 : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hm4 : 0 < m4) {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_iso : ∀ s ≤ H, IsCenteredIsotropic (u s) μ)
    (hm4_bdd : ∀ t ∈ Finset.Icc (L + 1) H, ∀ v : (Fin L × Fin p) × Fin p → ℝ,
      ‖WithLp.toLp 2 v‖ = 1 →
        Integrable (fun ω ↦ (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4) μ ∧
        ∫ ω, (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4 ∂μ ≤ m4)
    (hH_sample : 32 * m4 * ((L : ℝ) + 1) *
      (Real.log (2 * ((L : ℝ) + 1) / δ) +
        (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ) / δ)) ≤
      (H : ℝ) - (L : ℝ)) :
    1 - δ ≤ μ.real {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin} := by
  set d := (p : ℝ) ^ 2 * (L : ℝ)
  have h16d : 16 * (p : ℝ) ^ 2 * (L : ℝ) = 16 * d := by dsimp [d]; ring
  rw [h16d] at hH_sample
  have hd_ge_one : 1 ≤ d := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp [d]; nlinarith
  have hd_pos : 0 < d := by linarith
  have hlog_gt : 0 < Real.log (2 * ((L : ℝ) + 1) / δ) :=
    Real.log_pos ((one_lt_div hδ.1).mpr (by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith [hδ.2]))
  have hlog_cov_nn : 0 ≤ d * Real.log (1 + 16 * d / δ) :=
    mul_nonneg hd_pos.le (Real.log_nonneg (by linarith [div_pos (by positivity : 0 < 16 * d) hδ.1]))
  have hHL_pos : 0 < (H : ℝ) - (L : ℝ) := by
    have : 0 < 32 * m4 * ((L : ℝ) + 1) *
        (Real.log (2 * ((L : ℝ) + 1) / δ) + d * Real.log (1 + 16 * d / δ)) :=
      mul_pos (by positivity) (by linarith)
    linarith
  have hLH : L ≤ H := le_of_lt (Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ)))
  let η : ℝ≥0 := ⟨δ / (8 * d), div_nonneg hδ.1.le (by positivity)⟩
  have hη_ne : η ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    dsimp [η] at this
    exact (div_pos hδ.1 (by positivity)).ne' this
  have h2_div_η : 2 / (η : ℝ) = 16 * d / δ := by
    change 2 / (δ / (8 * d)) = 16 * d / δ
    have hδ_ne := hδ.1.ne'; have hd_ne := hd_pos.ne'; field_simp; ring
  set K := 2 * d * ((H : ℝ) - (L : ℝ)) / δ
  have hK_pos : 0 < K := div_pos (by positivity) hδ.1
  have hKη : K * (η : ℝ) ^ 2 ≤ ((H : ℝ) - (L : ℝ)) / 4 := by
    change (2 * d * ((H : ℝ) - (L : ℝ)) / δ) * (δ / (8 * d)) ^ 2 ≤ ((H : ℝ) - (L : ℝ)) / 4
    have hsimp : (2 * d * ((H : ℝ) - (L : ℝ)) / δ) * (δ / (8 * d)) ^ 2 =
        (δ / (32 * d)) * ((H : ℝ) - (L : ℝ)) := by
      have hδ_ne := hδ.1.ne'; have hd_ne := hd_pos.ne'; field_simp; ring
    rw [hsimp]
    have hfrac : δ / (32 * d) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith [hδ.2]
    nlinarith
  have hnorm_prob : μ.real {ω | K < ‖gramUtil L H (fun s ↦ u s ω)‖} ≤ δ / 2 := by
    let trCLM := (Matrix.traceLinearMap ((Fin L × Fin p) × Fin p) ℝ ℝ).toContinuousLinearMap
    have hgram_int : Integrable (fun ω ↦ gramUtil L H (fun s ↦ u s ω)) μ := by
      simp_rw [gramUtil_def]
      exact MeasureTheory.integrable_finsetSum _ fun t ht ↦
        (covariateVec_centered_isotropic hu_indep hu_iso
          (by have := (Finset.mem_Icc.mp ht).1; omega) (Finset.mem_Icc.mp ht).2).2.1
    have htr_int : Integrable (fun ω ↦ (gramUtil L H (fun s ↦ u s ω)).trace) μ :=
      trCLM.integrable_comp hgram_int
    have htr_mean : ∫ ω, (gramUtil L H (fun s ↦ u s ω)).trace ∂μ = ((H : ℝ) - (L : ℝ)) * d := by
      change ∫ ω, trCLM (gramUtil L H (fun s ↦ u s ω)) ∂μ = _
      rw [trCLM.integral_comp_comm hgram_int]
      have hmean_gram : ∫ ω, gramUtil L H (fun s ↦ u s ω) ∂μ =
          (((H : ℝ) - (L : ℝ)) • (1 : Matrix _ _ ℝ)) := by
        simp_rw [gramUtil_def]
        rw [MeasureTheory.integral_finsetSum _ fun t ht ↦
          (covariateVec_centered_isotropic hu_indep hu_iso
            (by have := (Finset.mem_Icc.mp ht).1; omega) (Finset.mem_Icc.mp ht).2).2.1]
        have h1 : ∀ t ∈ Finset.Icc (L + 1) H,
            ∫ ω, Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
              (covariateVec L (fun s ↦ u s ω) t) ∂μ = 1 := fun t ht ↦
          (covariateVec_centered_isotropic hu_indep hu_iso
            (by have := (Finset.mem_Icc.mp ht).1; omega) (Finset.mem_Icc.mp ht).2).2.2
        rw [sum_congr rfl h1]
        ext i j; simp [Nat.card_Icc, show H + 1 - (L + 1) = H - L by omega, Nat.cast_sub hLH]
      rw [hmean_gram]
      simp only [trCLM, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, d]
      push_cast; ring
    have hsub : {ω | K < ‖gramUtil L H (fun s ↦ u s ω)‖} ⊆
        {ω | K ≤ (gramUtil L H (fun s ↦ u s ω)).trace} := fun ω hω ↦
      le_of_lt (lt_of_lt_of_le hω (norm_le_trace_of_posSemidef (posSemidef_gramUtil L H _)))
    have htr_nn : ∀ ω : Ω, 0 ≤ (gramUtil L H (fun s ↦ u s ω)).trace := fun ω ↦ by
      rw [gramUtil_def, Matrix.trace_sum]
      exact sum_nonneg fun t _ ↦ sum_nonneg fun i _ ↦ by
        simp only [Matrix.diag_apply, Matrix.vecMulVec_apply]
        exact mul_self_nonneg _
    have hmarkov := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
      hK_pos.le).trans (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall htr_nn)
        htr_int K)
    rw [htr_mean] at hmarkov
    refine (le_div_iff₀' hK_pos).mpr hmarkov |>.trans_eq ?_
    simp only [K]; have := hδ.1.ne'; have := hd_pos.ne'; have := hHL_pos.ne'; field_simp
  have hcompl := persistence_of_excitation_net_core hp hL hδ hm4 hη_ne hu_indep hu_iso hm4_bdd
    hnorm_prob hKη (by rwa [h2_div_η])
  set Good := {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin}
  have huniv : (1 : ℝ) ≤ μ.real Good + μ.real Goodᶜ := by
    have h := measureReal_union_le (μ := μ) Good Goodᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  linarith

/-! ### 3. Improved Rademacher Sample Complexity and Asymptotic Persistence of Excitation -/

private theorem persistence_of_excitation_rademacher_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_law : ∀ s ≤ H, HasLaw (u s) (rademacherVecMeasure p) μ)
    (hH_sample : peSampleComplexity p L 9 δ ≤ (H : ℝ) - (L : ℝ)) :
    μ.real {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin}ᶜ ≤
      δ / 2 ∧ 0 < (H : ℝ) - (L : ℝ) := by
  have : IsProbabilityMeasure μ := (hu_law 0 (Nat.zero_le H)).isProbabilityMeasure
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  set d := (p : ℝ) ^ 2 * (L : ℝ)
  have hd_ge_one : 1 ≤ d := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp [d]; nlinarith
  have hd_pos : 0 < d := by linarith
  rw [peSampleComplexity_def] at hH_sample
  have h16d : 16 * (p : ℝ) ^ 2 * (L : ℝ) = 16 * d := by dsimp [d]; ring
  rw [h16d] at hH_sample
  have hlog_gt : 0 < Real.log (2 * ((L : ℝ) + 1) / δ) :=
    Real.log_pos ((one_lt_div hδ.1).mpr (by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith [hδ.2]))
  have hlog_cov_nn : 0 ≤ d * Real.log (1 + 16 * d) :=
    mul_nonneg hd_pos.le (Real.log_nonneg (by linarith))
  have hHL_pos : 0 < (H : ℝ) - (L : ℝ) := by
    have : 0 < 32 * ((L : ℝ) + 1) * 9 * (Real.log (2 * ((L : ℝ) + 1) / δ) +
        d * Real.log (1 + 16 * d)) := mul_pos (by positivity) (by linarith)
    linarith
  have hLH : L ≤ H := le_of_lt (Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ)))
  let η : ℝ≥0 := ⟨1 / (8 * d), by positivity⟩
  have hη_ne : η ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; dsimp [η] at this
    exact (div_pos one_pos (by positivity : 0 < 8 * d)).ne' this
  have h2_div_η : 2 / (η : ℝ) = 16 * d := by
    change 2 / (1 / (8 * d)) = 16 * d; have := hd_pos.ne'; field_simp; ring
  set K := ((H : ℝ) - (L : ℝ)) * d
  have hKη : K * (η : ℝ) ^ 2 ≤ ((H : ℝ) - (L : ℝ)) / 4 := by
    change (((H : ℝ) - (L : ℝ)) * d) * (1 / (8 * d)) ^ 2 ≤ ((H : ℝ) - (L : ℝ)) / 4
    have hsimp : (((H : ℝ) - (L : ℝ)) * d) * (1 / (8 * d)) ^ 2 =
        ((H : ℝ) - (L : ℝ)) / (64 * d) := by have := hd_pos.ne'; field_simp; ring
    rw [hsimp]
    exact div_le_div_of_nonneg_left hHL_pos.le (by norm_num) (by linarith)
  have hae_norm : ∀ᵐ ω ∂μ, ‖gramUtil L H (fun s ↦ u s ω)‖ ≤ K := by
    have hall : ∀ᵐ ω ∂μ, ∀ s : Fin (H + 1), u s.1 ω ∈ vertexActions p :=
      ae_all_iff.2 fun s ↦ (ae_mem_vertexActions_of_hasLaw_rademacherVecMeasure
        (hu_law s.1 (Nat.le_of_lt_succ s.2))).1
    filter_upwards [hall] with ω hω
    refine (norm_le_trace_of_posSemidef (posSemidef_gramUtil L H _)).trans ?_
    rw [gramUtil_def, Matrix.trace_sum]
    have htr_each : ∀ t ∈ Finset.Icc (L + 1) H,
        (Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
          (covariateVec L (fun s ↦ u s ω) t)).trace = d := by
      intro t ht; have ht_mem := Finset.mem_Icc.mp ht
      rw [Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have h1 : ∀ (k : Fin L) (b a : Fin p),
          Matrix.diag (Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
            (covariateVec L (fun s ↦ u s ω) t)) ((k, b), a) = 1 := by
        intro k b a
        simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, covariateVec_apply]
        have hs1 := mem_vertexSet_sq_eq_one (hω ⟨t - 1 - k.1, by omega⟩) b
        have hs2 := mem_vertexSet_sq_eq_one (hω ⟨t, by omega⟩) a
        nlinarith
      simp_rw [h1]; simp [d]; ring
    rw [sum_congr rfl htr_each, sum_const, Nat.card_Icc,
      show H + 1 - (L + 1) = H - L by omega, nsmul_eq_mul, Nat.cast_sub hLH]
  have hnorm_prob : μ.real {ω | K < ‖gramUtil L H (fun s ↦ u s ω)‖} ≤ 0 := by
    have hnull : μ {ω | K < ‖gramUtil L H (fun s ↦ u s ω)‖} = 0 := by
      have heq : {ω | K < ‖gramUtil L H (fun s ↦ u s ω)‖} =
          {ω | ¬ ‖gramUtil L H (fun s ↦ u s ω)‖ ≤ K} := by
        ext ω; simp only [Set.mem_ofPred_eq]; exact lt_iff_not_ge
      rw [heq]; exact ae_iff.mp hae_norm
    simp [Measure.real, hnull]
  have hiso : ∀ s ≤ H, IsCenteredIsotropic (u s) μ :=
    fun s hs ↦ isCenteredIsotropic_of_hasLaw_rademacherVecMeasure (hu_law s hs)
  have hm4_bdd : ∀ t ∈ Finset.Icc (L + 1) H, ∀ v : (Fin L × Fin p) × Fin p → ℝ,
      ‖WithLp.toLp 2 v‖ = 1 →
        Integrable (fun ω ↦ (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4) μ ∧
        ∫ ω, (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4 ∂μ ≤ 9 := by
    intro t ht v hv
    have ht_mem := Finset.mem_Icc.mp ht
    refine ⟨integrable_covariateVec_fourth_moment hu_indep hu_law (by omega) ht_mem.2 v, ?_⟩
    exact (covariateVec_fourth_moment_le_nine hu_indep hu_law (by omega) ht_mem.2 v).trans_eq
      (by rw [hv, one_pow, mul_one])
  have hsample_core : 32 * 9 * ((L : ℝ) + 1) *
      (Real.log (2 * ((L : ℝ) + 1) / δ) +
        (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 2 / (η : ℝ))) ≤ (H : ℝ) - (L : ℝ) := by
    rw [h2_div_η]
    have hcomm : 32 * (9 : ℝ) * ((L : ℝ) + 1) *
        (Real.log (2 * ((L : ℝ) + 1) / δ) + d * Real.log (1 + 16 * d)) =
        32 * ((L : ℝ) + 1) * 9 *
        (Real.log (2 * ((L : ℝ) + 1) / δ) + d * Real.log (1 + 16 * d)) := by ring
    linarith
  have hcompl := persistence_of_excitation_net_core hp hL hδ (by norm_num : (0 : ℝ) < 9) hη_ne
    hu_indep hiso hm4_bdd hnorm_prob hKη hsample_core
  exact ⟨by linarith, hHL_pos⟩

/-- Improved Rademacher persistence of excitation: for independent uniform Rademacher actions
`u_0, ..., u_H` on `{-1, +1}^p`, almost-sure boundedness eliminates the `1/δ` Markov factor inside
the covering logarithm, so whenever `peSampleComplexity p L 9 δ ≤ H - L`, with probability at least
`1 - δ` we have both `(H - L) / 4 ≤ λ_min(Ũ)` and `(gramUtil L H u).PosDef`. -/
theorem persistence_of_excitation_rademacher {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_law : ∀ s ≤ H, HasLaw (u s) (rademacherVecMeasure p) μ)
    (hH_sample : peSampleComplexity p L 9 δ ≤ (H : ℝ) - (L : ℝ)) :
    1 - δ ≤ μ.real {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
      (gramUtil L H (fun s ↦ u s ω)).PosDef} := by
  have : IsProbabilityMeasure μ := (hu_law 0 (Nat.zero_le H)).isProbabilityMeasure
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  obtain ⟨hcompl, hHL_pos⟩ :=
    persistence_of_excitation_rademacher_compl_le hp hL hδ hu_indep hu_law hH_sample
  set Good := {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin}
  set GoodPD := {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
    (gramUtil L H (fun s ↦ u s ω)).PosDef}
  have hGood_eq : Good = GoodPD := by
    ext ω; refine ⟨fun hω ↦ ⟨hω, ?_⟩, fun hω ↦ hω.1⟩
    exact posDef_of_pos_le_lambdaMin
      (Matrix.isHermitian_iff_isSymm.mp (posSemidef_gramUtil L H _).isHermitian)
      (by positivity : 0 < ((H : ℝ) - (L : ℝ)) / 4) hω
  rw [← hGood_eq]
  have huniv : (1 : ℝ) ≤ μ.real Good + μ.real Goodᶜ := by
    have h := measureReal_union_le (μ := μ) Good Goodᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  linarith [hδ.1]

/-- Almost-sure asymptotic persistence of excitation for Rademacher action sequences: for an
infinite mutually independent sequence `u_0, u_1, ...` of uniform Rademacher actions on
`{-1, +1}^p`, the Kronecker regressor sequence `φ_k = ũ_{L + 1 + k}` satisfies
`IsPersistentlyExciting` almost surely (`U = (1 / 4) I`). -/
theorem ae_isPersistentlyExciting_rademacher {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun u μ) (hu_law : ∀ s : ℕ, HasLaw (u s) (rademacherVecMeasure p) μ) :
    ∀ᵐ ω ∂μ, IsPersistentlyExciting (fun k ↦ covariateVec L (fun s ↦ u s ω) (L + 1 + k)) := by
  have : IsProbabilityMeasure μ := (hu_law 0).isProbabilityMeasure
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  set C₀ := 32 * ((L : ℝ) + 1) * 9
  set D₀ := (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ))
  set A₀ := Real.log (2 * ((L : ℝ) + 1))
  have hC₀_pos : 0 < C₀ := by positivity
  set M_thresh := max (2 : ℝ) (2 * (C₀ * (A₀ + D₀) + 2) + (8 * C₀) ^ 2)
  set N₁ : ℕ := Nat.ceil M_thresh + 1
  let U₀ : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ := (1 / 4 : ℝ) • 1
  have hU₀_pd : U₀.PosDef := by
    refine posDef_of_pos_le_lambdaMin (Matrix.isSymm_one.smul (1 / 4)) (c := 1 / 4)
      (by norm_num) ?_
    rw [Matrix.isSymm_one.lambdaMin_smul (by norm_num), Matrix.lambdaMin_one, mul_one]
  let Bad : ℕ → Set Ω := fun m ↦
    {ω | ¬ (U₀ ≤ (m : ℝ)⁻¹ • ∑ k ∈ range m,
      Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) (L + 1 + k))
        (covariateVec L (fun s ↦ u s ω) (L + 1 + k)))}
  have hgram_shift : ∀ (m : ℕ) (ω : Ω),
      ∑ k ∈ range m, Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) (L + 1 + k))
        (covariateVec L (fun s ↦ u s ω) (L + 1 + k)) =
      gramUtil L (L + m) (fun s ↦ u s ω) := fun m ω ↦ by
    rw [gramUtil_def]
    refine Finset.sum_bij (fun k _ ↦ L + 1 + k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun t ht ↦ ⟨t - (L + 1), mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega),
        by have := Finset.mem_Icc.mp ht; omega⟩)
      (fun _ _ ↦ rfl)
  have hBad_le : ∀ m ≥ N₁, μ (Bad m) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 2) ^ 2) := by
    intro m hm
    set δm : ℝ := 1 / ((m : ℝ) + 2) ^ 2
    have hm_pos : 1 ≤ m := by dsimp [N₁] at hm; omega
    have hδm_mem : δm ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      dsimp [δm]
      rw [div_lt_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hsample_m : peSampleComplexity p L 9 δm ≤ ((L + m : ℕ) : ℝ) - (L : ℝ) := by
      rw [peSampleComplexity_def]
      have hsub_eq : ((L + m : ℕ) : ℝ) - (L : ℝ) = (m : ℝ) := by push_cast; ring
      rw [hsub_eq]
      set z := (m : ℝ) + 2
      have hz_pos : 0 < z := by positivity
      have hm_ge : M_thresh ≤ (m : ℝ) := by
        have h1 : M_thresh ≤ (Nat.ceil M_thresh : ℝ) := Nat.le_ceil M_thresh
        have h2 : (Nat.ceil M_thresh : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by dsimp [N₁] at hm; omega : Nat.ceil M_thresh ≤ m)
        linarith
      have hz_ge1 : 2 * (C₀ * (A₀ + D₀) + 2) ≤ z := by
        have : 2 * (C₀ * (A₀ + D₀) + 2) + (8 * C₀) ^ 2 ≤ M_thresh := le_max_right _ _
        nlinarith [sq_nonneg (8 * C₀)]
      have hz_ge2 : (8 * C₀) ^ 2 ≤ z := by
        have : 2 * (C₀ * (A₀ + D₀) + 2) + (8 * C₀) ^ 2 ≤ M_thresh := le_max_right _ _
        have hA₀_nn : 0 ≤ A₀ := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          linarith)
        have hD₀_nn : 0 ≤ D₀ := mul_nonneg (by positivity)
          (Real.log_nonneg
            (by linarith [show (0 : ℝ) ≤ 16 * (p : ℝ) ^ 2 * (L : ℝ) by positivity]))
        nlinarith
      have hlog_eq : Real.log (2 * ((L : ℝ) + 1) / δm) = A₀ + 2 * Real.log z := by
        have h1 : 2 * ((L : ℝ) + 1) / δm = (2 * ((L : ℝ) + 1)) * z ^ 2 := by
          dsimp [δm, z]; field_simp
        rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have hlog_z : Real.log z ≤ 2 * Real.sqrt z := by
        have hsq : z = (Real.sqrt z) ^ 2 := (Real.sq_sqrt hz_pos.le).symm
        conv_lhs => rw [hsq]
        rw [Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz_pos)]
      have hsqrt_le : 8 * C₀ * Real.sqrt z ≤ z := by
        have h8 : 8 * C₀ ≤ Real.sqrt z := Real.le_sqrt_of_sq_le hz_ge2
        have hmul := mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg z)
        rwa [Real.mul_self_sqrt hz_pos.le] at hmul
      rw [hlog_eq]
      change C₀ * (A₀ + 2 * Real.log z + D₀) ≤ (m : ℝ)
      have hstep1 : C₀ * (A₀ + 2 * Real.log z + D₀) ≤ C₀ * (A₀ + D₀) + 4 * C₀ * Real.sqrt z := by
        nlinarith
      nlinarith
    have hind_m : iIndepFun (fun s : Fin (L + m + 1) ↦ u s.1) μ :=
      hu_indep.precomp Fin.val_injective
    obtain ⟨hcompl_m, _⟩ := persistence_of_excitation_rademacher_compl_le hp hL hδm_mem hind_m
      (fun s _ ↦ hu_law s) hsample_m
    set Good_m := {ω | (((L + m : ℕ) : ℝ) - (L : ℝ)) / 4 ≤
      (gramUtil L (L + m) (fun s ↦ u s ω)).lambdaMin}
    have hBad_sub : Bad m ⊆ Good_mᶜ := by
      intro ω hω hGood
      apply hω
      rw [hgram_shift m ω]
      have hsub_eq : (((L + m : ℕ) : ℝ) - (L : ℝ)) / 4 = (m : ℝ) / 4 := by push_cast; ring
      have hloew : ((m : ℝ) / 4) • (1 : Matrix _ _ ℝ) ≤ gramUtil L (L + m) (fun s ↦ u s ω) := by
        have hl : (((L + m : ℕ) : ℝ) - (L : ℝ)) / 4 ≤
            (gramUtil L (L + m) (fun s ↦ u s ω)).lambdaMin := hGood
        rw [hsub_eq] at hl
        exact ((posSemidef_gramUtil L (L + m) _).isHermitian.le_lambdaMin_iff_smul_one_le _).mp hl
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hsmul : (m : ℝ)⁻¹ • (((m : ℝ) / 4) • (1 : Matrix _ _ ℝ)) ≤
          (m : ℝ)⁻¹ • gramUtil L (L + m) (fun s ↦ u s ω) := by
        rw [Matrix.le_iff] at hloew ⊢
        rw [← smul_sub]
        exact hloew.smul (by positivity)
      rwa [smul_smul, show (m : ℝ)⁻¹ * ((m : ℝ) / 4) = 1 / 4 by field_simp] at hsmul
    calc μ (Bad m)
        ≤ μ Good_mᶜ := measure_mono hBad_sub
      _ = ENNReal.ofReal (μ.real Good_mᶜ) :=
          (ENNReal.ofReal_toReal (measure_ne_top μ Good_mᶜ)).symm
      _ ≤ ENNReal.ofReal δm := ENNReal.ofReal_le_ofReal (hcompl_m.trans (by linarith [hδm_mem.1]))
  let BadTail : ℕ → Set Ω := fun m ↦ if N₁ ≤ m then Bad m else ∅
  have hBadTail_le : ∀ m : ℕ, μ (BadTail m) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 2) ^ 2) := fun m ↦ by
    by_cases hm : N₁ ≤ m
    · simp only [BadTail, hm, ↓reduceIte]; exact hBad_le m hm
    · simp only [BadTail, hm, ↓reduceIte, measure_empty, zero_le]
  have hsum_real : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 2) ^ 2) :=
    (summable_pow_div_add (1 : ℝ) 2 2 one_lt_two).congr fun m ↦
      Real.norm_of_nonneg (by positivity)
  have htsum_ne_top : (∑' m : ℕ, μ (BadTail m)) ≠ ⊤ := by
    have hle := tsum_le_tsum hBadTail_le
    have hfin : (∑' m : ℕ, ENNReal.ofReal (1 / ((m : ℝ) + 2) ^ 2)) =
        ENNReal.ofReal (∑' m : ℕ, 1 / ((m : ℝ) + 2) ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_real).symm
    exact ne_top_of_le_ne_top (hfin ▸ ENNReal.ofReal_ne_top) hle
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with ω hω
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hω
  rw [isPersistentlyExciting_def]
  refine ⟨U₀, hU₀_pd, max N₁ (max 1 M₀), le_trans (le_max_left 1 M₀) (le_max_right N₁ _),
    fun m hm ↦ ?_⟩
  have hm_N₁ : N₁ ≤ m := le_trans (le_max_left N₁ _) hm
  have hm_M₀ : M₀ ≤ m := le_trans (le_trans (le_max_right 1 M₀) (le_max_right N₁ _)) hm
  have hnot_tail := hM₀ m hm_M₀
  simp only [BadTail, hm_N₁, ↓reduceIte, Bad, Set.mem_ofPred_eq, not_not] at hnot_tail
  exact hnot_tail

end Papers.arxiv_2510_16208
