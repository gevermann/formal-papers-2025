module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.Defs
public import Papers.arxiv_2501_08263.Algorithm
public import Papers.arxiv_2501_08263.AbstractSGD
public import Papers.arxiv_2501_08263.AbstractSGDDiff
public import Papers.arxiv_2501_08263.SharpDrift

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Local Update Bounds for PEARL-SGD (Lemmas 2–3 and Round Identities)

This module connects the coordinatewise local SGD updates inside a communication round of
`PEARL-SGD` to the abstract SGD oracle of `AbstractSGD` / `AbstractSGDDiff`, and formalizes
Lemmas 2–3 and the one-round telescoping identities of Section 3.3 and Appendix B.1–B.3
(`1_arxiv.tex:545-576, 852-866, 1148-1171`). Lemma 1 lives in
`Papers.arxiv_2501_08263.RoundBasic`.

## Main declarations

- `Papers.arxiv_2501_08263.roundStochGrad`, `Papers.arxiv_2501_08263.roundLocalGrad`:
  per-step stochastic and exact local-slice gradient vectors in `PiLp 2 E`.
- `Papers.arxiv_2501_08263.pearlStoch_localOracle`,
  `Papers.arxiv_2501_08263.pearlStoch_localCocoercive`: slice-oracle and cocoercivity bridge.
- `Papers.arxiv_2501_08263.pearlStoch_round_coord_eq_sgdSeq`: coordinate equivalence between a
  round of `pearlStoch` and `sgdSeq`.
- `Papers.arxiv_2501_08263.pearlStoch_round_grad_norm_sq_le`: Lemma 3
  (`lemma:stochastic-gradient-descent-grad-norm-bound`, `1_arxiv.tex:570`).
- `Papers.arxiv_2501_08263.pearlStoch_round_coord_diff_sq_le`: Lemma 2
  (`lemma:local-GDA-iterate-difference-bound-stochastic-case`, `1_arxiv.tex:551`).
- `Papers.arxiv_2501_08263.pearlStoch_round_diff_sq_le`,
  `Papers.arxiv_2501_08263.pearlStoch_round_diff_norm_le`: joint round-drift bounds.
- `Papers.arxiv_2501_08263.pearlStoch_round_sq_dist_identity`: pointwise round-distance identity.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08263

section RoundVectorsAndCLM

private def singleLpCLM {ι : Type*} (E : ι → Type*) [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) :
    E i →L[ℝ] PiLp 2 E where
  toFun y := WithLp.toLp 2 (Pi.single i y)
  map_add' y z := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  map_smul' c y := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  cont := by
    refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne h]; exact continuous_const

private lemma toLp_eq_sum_singleLpCLM {ι : Type*} {E : ι → Type*} [DecidableEq ι] [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (z : ∀ i, E i) :
    WithLp.toLp 2 z = ∑ i : ι, singleLpCLM E i (z i) := by
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, singleLpCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact Pi.single_eq_of_ne (Ne.symm hij) _
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma condExp_toLp_ae_eq {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {m : MeasurableSpace Ω} (Z W : ∀ i : ι, Ω → E i)
    (hZ : ∀ i, Integrable (Z i) P) (hce : ∀ i, P[Z i | m] =ᵐ[P] W i) :
    P[fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω) | m] =ᵐ[P]
      fun ω ↦ WithLp.toLp 2 (fun i ↦ W i ω) := by
  classical
  have heq : (fun ω ↦ WithLp.toLp 2 (fun i ↦ Z i ω)) =
      ∑ i : ι, (singleLpCLM E i ∘ Z i) := by
    ext ω j
    simp only [Finset.sum_apply, Function.comp_apply]
    exact congrArg (fun x : PiLp 2 E ↦ x.ofLp j) (toLp_eq_sum_singleLpCLM (E := E) fun i ↦ Z i ω)
  have hint : ∀ i ∈ (Finset.univ : Finset ι), Integrable (singleLpCLM E i ∘ Z i) P :=
    fun i _ ↦ (singleLpCLM E i).integrable_comp (hZ i)
  have hsum := condExp_finsetSum hint m
  have hcomp : ∀ i : ι, P[singleLpCLM E i ∘ Z i | m] =ᵐ[P] singleLpCLM E i ∘ P[Z i | m] :=
    fun i ↦ ((singleLpCLM E i).comp_condExp_comm (hZ i)).symm
  have hce_all : ∀ᵐ ω ∂P, ∀ i : ι, P[Z i | m] ω = W i ω := ae_all_iff.mpr hce
  have hcomp_all : ∀ᵐ ω ∂P, ∀ i : ι,
      P[singleLpCLM E i ∘ Z i | m] ω = singleLpCLM E i (P[Z i | m] ω) := ae_all_iff.mpr hcomp
  rw [heq]
  filter_upwards [hsum, hcomp_all, hce_all] with ω hs hc hw
  have hs' : P[∑ i : ι, singleLpCLM E i ∘ Z i | m] ω =
      ∑ i : ι, P[singleLpCLM E i ∘ Z i | m] ω := by
    simpa only [Finset.sum_apply] using hs
  rw [hs']
  calc
    ∑ i : ι, P[singleLpCLM E i ∘ Z i | m] ω
        = ∑ i : ι, singleLpCLM E i (P[Z i | m] ω) :=
          Finset.sum_congr rfl fun i _ ↦ hc i
    _ = ∑ i : ι, singleLpCLM E i (W i ω) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg (singleLpCLM E i) (hw i)
    _ = WithLp.toLp 2 (fun i ↦ W i ω) := (toLp_eq_sum_singleLpCLM (E := E) fun i ↦ W i ω).symm

/-- Stochastic local-step gradient vector `(gStoch i (τ * p + s) (updatePlayer x_{τ p} i
x_{τ p + s}^i))_i` in `PiLp 2 E` at round `p`, step `s` (`1_arxiv.tex:859-861`). -/
@[expose] noncomputable def roundStochGrad {ι Ω : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p s : ℕ) (ω : Ω) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦
    gStoch i (τ * p + s) ω
      (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
        ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i))

/-- Exact local-step gradient vector `(G.grad i (updatePlayer x_{τ p} i x_{τ p + s}^i))_i` in
`PiLp 2 E` at round `p`, step `s` (`1_arxiv.tex:869, 874`). -/
@[expose] noncomputable def roundLocalGrad {ι Ω : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p s : ℕ) (ω : Ω) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦
    G.grad i
      (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
        ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i))

/-- Coordinate evaluation of `roundStochGrad`. -/
@[simp]
theorem roundStochGrad_apply {ι Ω : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p s : ℕ) (ω : Ω) (i : ι) :
    (roundStochGrad gStoch γ τ x₀ p s ω).ofLp i =
      gStoch i (τ * p + s) ω
        (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
          ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i)) :=
  rfl

/-- Coordinate evaluation of `roundLocalGrad`. -/
@[simp]
theorem roundLocalGrad_apply {ι Ω : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p s : ℕ) (ω : Ω) (i : ι) :
    (roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i =
      G.grad i
        (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
          ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i)) :=
  rfl

/-- At `s = 0`, `roundLocalGrad` equals `jointGrad G (x_{τ * p})`. -/
@[simp]
theorem roundLocalGrad_zero {ι Ω : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : MpFLGame ι E) (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p : ℕ) (ω : Ω) :
    roundLocalGrad G gStoch γ τ x₀ p 0 ω =
      jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) := by
  ext i
  simp

end RoundVectorsAndCLM

section RoundTelescoping

variable {ι Ω : Type*} {E : ι → Type*} [DecidableEq ι]
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Inside round `p` with constant step-size `γ₀` for steps `0..τ-1`, player `i`'s iterates
`(x_{τ * p + t} ω).ofLp i` for `t ≤ τ` coincide identically with `sgdSeq` on player `i`'s
local slice (`1_arxiv.tex:1152-1162`). -/
theorem pearlStoch_round_coord_eq_sgdSeq (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i)
    (γ : ℕ → ℝ) {τ : ℕ} (x₀ : Ω → PiLp 2 E) (p : ℕ) {γ₀ : ℝ}
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) (i : ι) :
    ∀ t ≤ τ, ∀ ω : Ω,
      (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i =
        sgdSeq (fun s ω' y ↦ gStoch i (τ * p + s) ω'
            (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω') i y))
          γ₀ (fun ω' ↦ (pearlStoch gStoch γ τ x₀ (τ * p) ω').ofLp i) t ω
  | 0, _, ω => by simp
  | t + 1, ht, ω => by
    have ht_lt : t < τ := Nat.lt_of_succ_le ht
    have ih := pearlStoch_round_coord_eq_sgdSeq gStoch γ x₀ p hγ_const i t ht_lt.le ω
    rw [← Nat.add_assoc, pearlStoch_round_step gStoch γ x₀ p t ht_lt ω i, hγ_const t ht_lt,
      sgdSeq_succ, ih]

/-- Vector telescoping identity across `t ≤ τ` local steps in round `p`:
`x_{τ * p} ω - x_{τ * p + t} ω = γ₀ • ∑ s ∈ Finset.range t, roundStochGrad ... p s ω`. -/
theorem pearlStoch_round_sub_eq_smul_sum (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i)
    (γ : ℕ → ℝ) {τ : ℕ} (x₀ : Ω → PiLp 2 E) (p : ℕ) {γ₀ : ℝ}
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) {t : ℕ} (ht : t ≤ τ) (ω : Ω) :
    pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + t) ω =
      γ₀ • ∑ s ∈ Finset.range t, roundStochGrad gStoch γ τ x₀ p s ω := by
  ext i
  have hcoord := pearlStoch_round_coord_eq_sgdSeq gStoch γ x₀ p hγ_const i t ht ω
  have htele := sub_sgdSeq_eq_smul_sum
    (fun s ω' y ↦ gStoch i (τ * p + s) ω'
      (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω') i y))
    γ₀ (fun ω' ↦ (pearlStoch gStoch γ τ x₀ (τ * p) ω').ofLp i) t ω
  have hmatch : ∀ s ∈ Finset.range t,
      gStoch i (τ * p + s) ω
        (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
          (sgdSeq (fun s' ω' y ↦ gStoch i (τ * p + s') ω'
            (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω') i y))
            γ₀ (fun ω' ↦ (pearlStoch gStoch γ τ x₀ (τ * p) ω').ofLp i) s ω)) =
      (roundStochGrad gStoch γ τ x₀ p s ω).ofLp i := by
    intro s hs
    have hs_le : s ≤ τ := (Finset.mem_range.mp hs).le.trans ht
    rw [← pearlStoch_round_coord_eq_sgdSeq gStoch γ x₀ p hγ_const i s hs_le ω]
    rfl
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply]
  rw [hcoord, htele, Finset.sum_congr rfl hmatch]

/-- Full-round `x_{τ * p} - x_{τ * (p + 1)}` telescoping identity. -/
theorem pearlStoch_round_sub_full_eq_smul_sum (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i)
    (γ : ℕ → ℝ) {τ : ℕ} (x₀ : Ω → PiLp 2 E) (p : ℕ) {γ₀ : ℝ}
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) (ω : Ω) :
    pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω =
      γ₀ • ∑ s ∈ Finset.range τ, roundStochGrad gStoch γ τ x₀ p s ω := by
  rw [mul_add, mul_one]
  exact pearlStoch_round_sub_eq_smul_sum gStoch γ x₀ p hγ_const le_rfl ω

end RoundTelescoping

section SqDistIdentity

/-- Pointwise norm-squared telescoping identity for one full round of `PEARL-SGD`
(`1_arxiv.tex:852-857`). -/
theorem pearlStoch_round_sq_dist_identity {ι Ω : Type*} {E : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i)
    (γ : ℕ → ℝ) {τ : ℕ} (x₀ : Ω → PiLp 2 E) (p : ℕ) {γ₀ : ℝ}
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) (xStar : PiLp 2 E) (ω : Ω) :
    ‖pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar‖ ^ 2 =
      ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 -
        2 * γ₀ * ∑ s ∈ Finset.range τ,
          ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ +
        ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω‖ ^ 2 := by
  have hsub := pearlStoch_round_sub_full_eq_smul_sum gStoch γ x₀ p hγ_const ω
  have hinner : ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
      pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω⟫_ℝ =
      γ₀ * ∑ s ∈ Finset.range τ,
        ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ := by
    rw [hsub, inner_smul_right, inner_sum]
  have hid : pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar =
      (pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar) -
        (pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω) := by
    abel
  rw [hid, norm_sub_sq_real, hinner]
  ring

end SqDistIdentity

section LocalCocoercivity

/-- Pointwise Baillon–Haddad cocoercivity `GradCocoercive (L i)` of player `i`'s local slice
gradient under `(CVX)` and `(SM)`. -/
theorem pearlStoch_localCocoercive {ι Ω : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} {L : ι → ℝ} (hcvx : HasCVX G) (hsm : HasSM G L)
    (gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i) (γ : ℕ → ℝ) (τ : ℕ)
    (x₀ : Ω → PiLp 2 E) (p : ℕ) (i : ι) :
    GradCocoercive (L i)
      (fun ω y ↦ G.grad i (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i y)) :=
  fun ω y z ↦ baillon_haddad_slice hcvx hsm i (pearlStoch gStoch γ τ x₀ (τ * p) ω) y z

end LocalCocoercivity

section LocalOracleAndLemmas23

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Slice-oracle bridge: fixing player `i` and synchronization iterate `x_{τ * p}` in `PEARL-SGD`
induces an `AbstractGradOracle` on `E i` along `shiftFiltration ℱ (τ * p)` with Lipschitz
constant `L i` and noise bound `σ i` (`1_arxiv.tex:913-917, 1152-1160`). -/
theorem pearlStoch_localOracle {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) (τ : ℕ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P) (p : ℕ) (i : ι) :
    AbstractGradOracle P (shiftFiltration ℱ (τ * p))
      (fun ω y ↦ G.grad i (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i y))
      (fun s ω y ↦ gStoch i (τ * p + s) ω
        (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i y))
      (L i) (σ i) := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  refine
    { L_nonneg := hsm.nonneg i
      rho_nonneg := hbv.sigma_nonneg i
      grad_lipschitz := fun ω y z ↦ hsm.lipschitz i _ y z
      grad_stronglyMeasurable := fun m Y hm _hmo hYm ↦ ?_
      oracle_memLp := fun s Y hYm hYlp ↦ ?_
      unbiased := fun s Y hYm hYlp ↦ ?_
      var_le := fun s Y hYm hYlp ↦ ?_ }
  · have hmSync : StronglyMeasurable[m] (pearlStoch gStoch γ τ x₀ (τ * p)) :=
      hxSync.2.2.1.mono hm
    exact hbv.grad_stronglyMeasurable i m _ (stronglyMeasurable_updatePlayer i hmSync hYm)
  · have hSyncm : StronglyMeasurable[ℱ (τ * p + s)] (pearlStoch gStoch γ τ x₀ (τ * p)) :=
      hxSync.2.2.1.mono (ℱ.mono (Nat.le_add_right (τ * p) s))
    have hUm := stronglyMeasurable_updatePlayer i hSyncm hYm
    have hUlp := memLp_updatePlayer i hxSync.2.2.2 hYlp
    rw [shiftFiltration_apply, ← Nat.add_assoc]
    exact hbv.oracle_memLp i (τ * p + s) _ hUm hUlp
  · have hSyncm : StronglyMeasurable[ℱ (τ * p + s)] (pearlStoch gStoch γ τ x₀ (τ * p)) :=
      hxSync.2.2.1.mono (ℱ.mono (Nat.le_add_right (τ * p) s))
    have hUm := stronglyMeasurable_updatePlayer i hSyncm hYm
    have hUlp := memLp_updatePlayer i hxSync.2.2.2 hYlp
    exact hbv.unbiased i (τ * p + s) _ hUm hUlp
  · have hSyncm : StronglyMeasurable[ℱ (τ * p + s)] (pearlStoch gStoch γ τ x₀ (τ * p)) :=
      hxSync.2.2.1.mono (ℱ.mono (Nat.le_add_right (τ * p) s))
    have hUm := stronglyMeasurable_updatePlayer i hSyncm hYm
    have hUlp := memLp_updatePlayer i hxSync.2.2.2 hYlp
    exact hbv.var_le i (τ * p + s) _ hUm hUlp

/-- Measurability, `L²(P)`-membership, and conditional unbiasedness of `roundStochGrad` and
`roundLocalGrad` for any `s : ℕ`. -/
theorem roundGrads_adapted_condExp {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) (τ : ℕ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P) (p s : ℕ) :
    StronglyMeasurable[ℱ (τ * p + s + 1)] (roundStochGrad gStoch γ τ x₀ p s) ∧
    MemLp (roundStochGrad gStoch γ τ x₀ p s) 2 P ∧
    StronglyMeasurable[ℱ (τ * p + s)] (roundLocalGrad G gStoch γ τ x₀ p s) ∧
    MemLp (roundLocalGrad G gStoch γ τ x₀ p s) 2 P ∧
    P[roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p + s)] =ᵐ[P]
      roundLocalGrad G gStoch γ τ x₀ p s := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hxStep := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p + s)
  have hSync_m : StronglyMeasurable[ℱ (τ * p + s)] (pearlStoch gStoch γ τ x₀ (τ * p)) :=
    hxSync.2.2.1.mono (ℱ.mono (Nat.le_add_right _ _))
  have hq : ∀ i : ι,
      StronglyMeasurable[ℱ (τ * p + s)]
        (fun ω ↦ updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
          ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i)) ∧
      MemLp
        (fun ω ↦ updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
          ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i)) 2 P := fun i ↦
    ⟨stronglyMeasurable_updatePlayer i hSync_m (stronglyMeasurable_ofLp hxStep.2.2.1 i),
      memLp_updatePlayer i hxSync.2.2.2 (memLp_ofLp hxStep.2.2.2 i)⟩
  have hor : ∀ i : ι,
      StronglyMeasurable[ℱ (τ * p + s + 1)] (fun ω ↦ (roundStochGrad gStoch γ τ x₀ p s ω).ofLp i) ∧
      MemLp (fun ω ↦ (roundStochGrad gStoch γ τ x₀ p s ω).ofLp i) 2 P := fun i ↦
    hbv.oracle_memLp i (τ * p + s) _ (hq i).1 (hq i).2
  have hgm : ∀ i : ι,
      StronglyMeasurable[ℱ (τ * p + s)]
        (fun ω ↦ (roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i) := fun i ↦
    hbv.grad_stronglyMeasurable i (ℱ (τ * p + s)) _ (hq i).1
  have hunb : ∀ i : ι,
      P[fun ω ↦ (roundStochGrad gStoch γ τ x₀ p s ω).ofLp i | ℱ (τ * p + s)] =ᵐ[P]
        fun ω ↦ (roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i := fun i ↦
    hbv.unbiased i (τ * p + s) _ (hq i).1 (hq i).2
  have hloc_lp : ∀ i : ι,
      MemLp (fun ω ↦ (roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i) 2 P := fun i ↦ by
    have h0 := (hbv.oracle_memLp i (τ * p) (pearlStoch gStoch γ τ x₀ (τ * p))
      hxSync.2.2.1 hxSync.2.2.2).2.condExp (m := ℱ (τ * p)) one_le_two
    have hg0 : MemLp (fun ω ↦ G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)) 2 P :=
      h0.ae_eq (hbv.unbiased i (τ * p) _ hxSync.2.2.1 hxSync.2.2.2)
    have hsm0 : StronglyMeasurable[m₀]
        (fun ω ↦ (roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i) :=
      (hgm i).mono (ℱ.le (τ * p + s))
    have hbound : MemLp (fun ω ↦
        ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ +
          L i * ‖(pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i -
            (pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i‖) 2 P :=
      hg0.norm.add (((memLp_ofLp hxStep.2.2.2 i).sub (memLp_ofLp hxSync.2.2.2 i)).norm.const_mul _)
    refine hbound.mono' hsm0.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have hlip := hsm.lipschitz i (pearlStoch gStoch γ τ x₀ (τ * p) ω)
      ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i)
      ((pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i)
    rw [updatePlayer_eq_self] at hlip
    calc
      ‖(roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i‖
          ≤ ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ +
              ‖(roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i -
                G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ +
              L i * ‖(pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i -
                (pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i‖ := add_le_add_right hlip _
  refine ⟨stronglyMeasurable_toLp fun i ↦ (hor i).1, memLp_toLp fun i ↦ (hor i).2,
    stronglyMeasurable_toLp hgm, memLp_toLp hloc_lp, ?_⟩
  exact condExp_toLp_ae_eq
    (fun i ω ↦ (roundStochGrad gStoch γ τ x₀ p s ω).ofLp i)
    (fun i ω ↦ (roundLocalGrad G gStoch γ τ x₀ p s ω).ofLp i)
    (fun i ↦ memLp_one_iff_integrable.mp ((hor i).2.mono_exponent one_le_two))
    hunb

/-- Tower-rule corollary:
`P[roundStochGrad ... p s | ℱ (τ * p)] =ᵐ[P] P[roundLocalGrad ... p s | ℱ (τ * p)]`. -/
theorem roundStochGrad_condExp_round {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) (τ : ℕ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P) (p s : ℕ) :
    P[roundStochGrad gStoch γ τ x₀ p s | ℱ (τ * p)] =ᵐ[P]
      P[roundLocalGrad G gStoch γ τ x₀ p s | ℱ (τ * p)] := by
  have ha := roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p s
  have htw := (condExp_condExp_of_le (μ := P) (m₁ := ℱ (τ * p)) (m₂ := ℱ (τ * p + s))
    (f := roundStochGrad gStoch γ τ x₀ p s)
    (ℱ.mono (Nat.le_add_right _ _)) (ℱ.le (τ * p + s))).symm
  exact htw.trans (condExp_congr_ae ha.2.2.2.2)

/-- **Lemma 3** (`lemma:stochastic-gradient-descent-grad-norm-bound`, `1_arxiv.tex:570-576`):
for each player `i` and round `p`, if `0 < γ₀` with `γ₀ * L i ≤ 2` and `γ (τ * p + s) = γ₀`
for `s < τ`, then for `t ≤ τ`,
`𝔼[‖∇f_i(x_{τp+t}^i; x_{τp}^{-i})‖² | ℱ_{τp}] ≤ ‖∇f_i(x_{τp})‖² + 2 t γ₀ L_i σ_i²`. -/
theorem pearlStoch_round_grad_norm_sq_le {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) (i : ι) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγL2 : γ₀ * L i ≤ 2)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) {t : ℕ} (ht : t ≤ τ) :
    P[fun ω ↦ ‖G.grad i (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
        ((pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i))‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
      fun ω ↦ ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 +
        2 * (t : ℝ) * γ₀ * L i * (σ i) ^ 2 := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hor := pearlStoch_localOracle hsm hbv γ τ hx₀m hx₀lp p i
  have hcoco := pearlStoch_localCocoercive hcvx hsm gStoch γ τ x₀ p i
  have hsgd := sgd_grad_norm_sq_le hor hcoco hγ₀ hγL2
    (stronglyMeasurable_ofLp hxSync.2.2.1 i) (memLp_ofLp hxSync.2.2.2 i) t
  have hcoord : ∀ ω,
      sgdSeq (fun s ω' y ↦ gStoch i (τ * p + s) ω'
          (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω') i y))
        γ₀ (fun ω' ↦ (pearlStoch gStoch γ τ x₀ (τ * p) ω').ofLp i) t ω =
      (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i :=
    fun ω ↦ (pearlStoch_round_coord_eq_sgdSeq gStoch γ x₀ p hγ_const i t ht ω).symm
  filter_upwards [hsgd] with ω hω
  simpa only [shiftFiltration_apply, Nat.add_zero, hcoord, updatePlayer_eq_self] using hω

/-- **Lemma 2** (`lemma:local-GDA-iterate-difference-bound-stochastic-case`,
`1_arxiv.tex:551-559`): for each player `i` and round `p`, if `0 < γ₀` satisfies `γ₀ * L i ≤ 1`,
`γ₀ * L i * ((τ : ℝ) - 1) ≤ 1`, and `γ (τ * p + s) = γ₀` for `s < τ`, then for `t ≤ τ`,
`𝔼[‖x_{τp}^i - x_{τp+t}^i‖² | ℱ_{τp}] ≤ γ₀² t² ‖∇f_i(x_{τp})‖² +`
`γ₀² t (1 + 2(t-1)(t+1)γ₀ L_i) σ_i²`. -/
theorem pearlStoch_round_coord_diff_sq_le {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) (i : ι) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγL1 : γ₀ * L i ≤ 1) (hγLτ : γ₀ * L i * ((τ : ℝ) - 1) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) {t : ℕ} (ht : t ≤ τ) :
    P[fun ω ↦ ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i -
        (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
      fun ω ↦ γ₀ ^ 2 * (t : ℝ) ^ 2 * ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 +
        γ₀ ^ 2 * (t : ℝ) * (1 + 2 * ((t : ℝ) - 1) * ((t : ℝ) + 1) * γ₀ * L i) * (σ i) ^ 2 := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hor := pearlStoch_localOracle hsm hbv γ τ hx₀m hx₀lp p i
  have hcoco := pearlStoch_localCocoercive hcvx hsm gStoch γ τ x₀ p i
  have hγLt : γ₀ * L i * ((t : ℝ) - 1) ≤ 1 := by
    have ht_le : (t : ℝ) - 1 ≤ (τ : ℝ) - 1 := sub_le_sub_right (by exact_mod_cast ht) 1
    have hnn : 0 ≤ γ₀ * L i := mul_nonneg hγ₀.le (hsm.nonneg i)
    exact (mul_le_mul_of_nonneg_left ht_le hnn).trans hγLτ
  have hsgd := sgd_iterate_diff_sq_le hor hcoco hγ₀ (by linarith) hγLt
    (stronglyMeasurable_ofLp hxSync.2.2.1 i) (memLp_ofLp hxSync.2.2.2 i)
  have hcoord : ∀ ω,
      sgdSeq (fun s ω' y ↦ gStoch i (τ * p + s) ω'
          (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω') i y))
        γ₀ (fun ω' ↦ (pearlStoch gStoch γ τ x₀ (τ * p) ω').ofLp i) t ω =
      (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i :=
    fun ω ↦ (pearlStoch_round_coord_eq_sgdSeq gStoch γ x₀ p hγ_const i t ht ω).symm
  filter_upwards [hsgd] with ω hω
  simpa only [shiftFiltration_apply, Nat.add_zero, hcoord, updatePlayer_eq_self] using hω

/-- Joint squared round-drift bound summed across all players (`1_arxiv.tex:545, 557`). -/
theorem pearlStoch_round_diff_sq_le {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγL1 : γ₀ * Lmax L ≤ 1) (hγLτ : γ₀ * Lmax L * ((τ : ℝ) - 1) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) {t : ℕ} (ht : t ≤ τ) :
    P[fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω -
        pearlStoch gStoch γ τ x₀ (τ * p + t) ω‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
      fun ω ↦ γ₀ ^ 2 * (t : ℝ) ^ 2 * ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 +
        γ₀ ^ 2 * (t : ℝ) * (1 + 2 * ((t : ℝ) - 1) * ((t : ℝ) + 1) * γ₀ * Lmax L) *
          totalVariance σ := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · filter_upwards with ω
    simp
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hxStep := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p + t)
  have hint_i : ∀ i : ι, Integrable (fun ω ↦
      ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i -
        (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i‖ ^ 2) P := fun i ↦
    ((memLp_ofLp hxSync.2.2.2 i).sub (memLp_ofLp hxStep.2.2.2 i)).integrable_norm_pow two_ne_zero
  have hsum_eq : (fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω -
      pearlStoch gStoch γ τ x₀ (τ * p + t) ω‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i -
        (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i‖ ^ 2 := by
    ext ω
    rw [PiLp.norm_sq_eq_of_L2 E]
    simp
  have hfin := condExp_finsetSum_apply (P := P) (ℱ (τ * p)) Finset.univ
    (fun i ω ↦ ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i -
      (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i‖ ^ 2)
    (fun i _ ↦ hint_i i)
  have hcoord : ∀ i : ι,
      P[fun ω ↦ ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i -
          (pearlStoch gStoch γ τ x₀ (τ * p + t) ω).ofLp i‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
        fun ω ↦ γ₀ ^ 2 * (t : ℝ) ^ 2 * ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 +
          γ₀ ^ 2 * (t : ℝ) * (1 + 2 * ((t : ℝ) - 1) * ((t : ℝ) + 1) * γ₀ * L i) * (σ i) ^ 2 := by
    intro i
    have hLi : L i ≤ Lmax L := le_lmax L i
    have h1 : γ₀ * L i ≤ 1 := (mul_le_mul_of_nonneg_left hLi hγ₀.le).trans hγL1
    have h2 : γ₀ * L i * ((τ : ℝ) - 1) ≤ 1 := by
      have ht1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast htpos.trans_le ht
        linarith
      have hLi1 : γ₀ * L i ≤ γ₀ * Lmax L := mul_le_mul_of_nonneg_left hLi hγ₀.le
      exact (mul_le_mul_of_nonneg_right hLi1 ht1).trans hγLτ
    exact pearlStoch_round_coord_diff_sq_le hcvx hsm hbv γ hx₀m hx₀lp p i hγ₀ h1 h2 hγ_const ht
  have hae : ∀ᵐ ω ∂P, ∀ i : ι,
      P[fun ω' ↦ ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω').ofLp i -
          (pearlStoch gStoch γ τ x₀ (τ * p + t) ω').ofLp i‖ ^ 2 | ℱ (τ * p)] ω ≤
        γ₀ ^ 2 * (t : ℝ) ^ 2 * ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 +
          γ₀ ^ 2 * (t : ℝ) * (1 + 2 * ((t : ℝ) - 1) * ((t : ℝ) + 1) * γ₀ * L i) *
            (σ i) ^ 2 := ae_all_iff.mpr hcoord
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
    linarith
  filter_upwards [hfin, hae] with ω hf hω
  rw [hsum_eq, hf]
  have hsum1 : ∑ i : ι,
      P[fun ω' ↦ ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω').ofLp i -
          (pearlStoch gStoch γ τ x₀ (τ * p + t) ω').ofLp i‖ ^ 2 | ℱ (τ * p)] ω ≤
      ∑ i : ι, (γ₀ ^ 2 * (t : ℝ) ^ 2 * ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 +
        γ₀ ^ 2 * (t : ℝ) * (1 + 2 * ((t : ℝ) - 1) * ((t : ℝ) + 1) * γ₀ * Lmax L) *
          (σ i) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ (hω i).trans ?_
    have hLi := le_lmax L i
    gcongr
  refine hsum1.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, totalVariance_def]
  have hFsq : ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 =
      ∑ i : ι, ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 E]
    simp
  rw [hFsq]

/-- Conditional `L¹` round-drift bound `P[‖x_{τ * p} - x_{τ * p + t}‖ | ℱ (τ * p)] ≤ᵐ driftRms`
obtained from `pearlStoch_round_diff_sq_le` and `condExp_norm_le_sqrt_condExp_sq`. -/
theorem pearlStoch_round_diff_norm_le {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγL1 : γ₀ * Lmax L ≤ 1) (hγLτ : γ₀ * Lmax L * ((τ : ℝ) - 1) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) {t : ℕ} (ht : t ≤ τ) :
    P[fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω -
        pearlStoch gStoch γ τ x₀ (τ * p + t) ω‖ | ℱ (τ * p)] ≤ᵐ[P]
      fun ω ↦ driftRms γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
        (Real.sqrt (totalVariance σ)) t := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hxStep := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p + t)
  have hL1 := condExp_norm_le_sqrt_condExp_sq (P := P) (ℱ.le (τ * p))
    (hxSync.2.2.2.sub hxStep.2.2.2)
  have hL2 := pearlStoch_round_diff_sq_le hcvx hsm hbv γ hx₀m hx₀lp p hγ₀ hγL1 hγLτ hγ_const ht
  filter_upwards [hL1, hL2] with ω h1 h2
  refine h1.trans ((Real.sqrt_le_sqrt h2).trans_eq ?_)
  rw [driftRms_def, Real.sq_sqrt (totalVariance_nonneg σ)]
  congr 1
  ring

end LocalOracleAndLemmas23

end Papers.arxiv_2501_08263

end
