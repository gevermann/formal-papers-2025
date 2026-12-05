module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997, https://arxiv.org/abs/2508.20997. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
"On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback",
arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2508_20997/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal Directed Policies and Sensing Capacity (`arXiv:2508.20997`, Section II)

Formalization of causal directed input policies, single- and multi-block
joint laws, per-block state estimators, and sensing rate and
sensing capacity from Siyao Li,
Shuangyang Li, and Giuseppe Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels
with Block Memory and Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.CausalInputPolicy`, `Papers.arxiv_2508_20997.directedPolicyProb`,
  `Papers.arxiv_2508_20997.blockJointPMF`, `Papers.arxiv_2508_20997.blockJointPMF_apply`,
  `Papers.arxiv_2508_20997.map_fst_blockJointPMF`,
  `Papers.arxiv_2508_20997.blockJointPMF_condIndep_state_input`.
- `Papers.arxiv_2508_20997.PerBlockEstimator`,
  `Papers.arxiv_2508_20997.multiBlockJointPMF`, `Papers.arxiv_2508_20997.blockSensingRate`,
  `Papers.arxiv_2508_20997.multiBlockSensingRate`,
  `Papers.arxiv_2508_20997.multiBlockSensingRate_eq_avg_blockSensingRate`,
  `Papers.arxiv_2508_20997.admissibleMarginalPolicies`,
  `Papers.arxiv_2508_20997.sensingCapacity`,
  `Papers.arxiv_2508_20997.multiBlockSensingRate_le_sensingCapacity`,
  `Papers.arxiv_2508_20997.sensingCapacity_eq_sSup_multiBlock`.

## Source correspondence

- Equation (1) (`\label{directed-P}`, lines 200–207): `CausalInputPolicy`,
  `directedPolicyProb`, `blockJointPMF`, `multiBlockJointPMF`.
- Causal input conditional independence (lines 224–225):
  `blockJointPMF_condIndep_state_input`.
- Definition 1 (`\label{def:stateEstimation}`, lines 234–244): `PerBlockEstimator`.
- Definition 2 (`\label{def:sensing-rate}`, lines 246–263) and Equation (6)
  (`\label{eq:sensing-original}`, lines 306–309): `blockSensingRate`, `multiBlockSensingRate`,
  `multiBlockSensingRate_eq_avg_blockSensingRate`, `admissibleMarginalPolicies`,
  `sensingCapacity`, `sensingCapacity_eq_sSup_multiBlock`.

## Formalization Notes

- Notation in Equation (6) (line 308): Definition 2 (`\label{def:sensing-rate}`, line 255) denotes
  the sensing capacity by $\Omega(B, \mathsf{Q})$ and the sensing rate by $\Upsilon(B, \mathsf{Q})$,
  whereas line 308 writes $\Upsilon(B, \mathsf{Q})$ for the maximized single-block objective; both
  multi-block and single-block optima coincide (`sensingCapacity_eq_sSup_multiBlock`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_20997

section DirectedPoliciesAndCapacity

/-- Causal directed input policy $P_{\underline{X}^Q \| Z^Q}$
(Equation (1), line 206): at slot $t \in \mathrm{Fin}\,Q$, selects a
distribution $\mathrm{PMF}\,X$ depending on $(x^{t-1}, z^{t-1})$. -/
abbrev CausalInputPolicy (Q : ℕ) (X : Type*) : Type _ :=
  ∀ t : Fin Q, (Fin t.val → X) → (Fin t.val → Bool) → PMF X

/-- Directed policy factor
$\prod_{t \in \mathrm{Fin}\,Q} \pi_t(x_t \mid x^{t-1}, z^{t-1})$ in `ℝ≥0∞`
(Equation (1)). -/
def directedPolicyProb {Q : ℕ} {X : Type*} (π : CausalInputPolicy Q X)
    (x : Fin Q → X) (z : Fin Q → Bool) : ℝ≥0∞ :=
  ∏ t : Fin Q, π t (fun k ↦ x ⟨k.1, k.2.trans t.2⟩) (fun k ↦ z ⟨k.1, k.2.trans t.2⟩) (x t)

/-- Definitional unfolding of `directedPolicyProb`. -/
lemma directedPolicyProb_def {Q : ℕ} {X : Type*} (π : CausalInputPolicy Q X)
    (x : Fin Q → X) (z : Fin Q → Bool) :
    directedPolicyProb π x z =
      ∏ t : Fin Q,
        π t (fun k ↦ x ⟨k.1, k.2.trans t.2⟩) (fun k ↦ z ⟨k.1, k.2.trans t.2⟩) (x t) := rfl

/-- At horizon $Q = 0$, `directedPolicyProb` equals $1$. -/
@[simp, grind =]
lemma directedPolicyProb_zero {X : Type*} (π : CausalInputPolicy 0 X)
    (x : Fin 0 → X) (z : Fin 0 → Bool) : directedPolicyProb π x z = 1 := by
  simp [directedPolicyProb_def]

private lemma snoc_castSucc_nd {n : ℕ} {α : Type*} (p : Fin n → α) (a : α) (i : Fin n) :
    Fin.snoc (α := fun _ ↦ α) p a i.castSucc = p i := by simp

private lemma init_snoc_nd {n : ℕ} {α : Type*} (p : Fin n → α) (a : α) :
    Fin.init (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) p a) = p := by simp

/-- Factorization of `directedPolicyProb` over `Fin.snoc`. -/
lemma directedPolicyProb_snoc {Q : ℕ} {X : Type*} (π : CausalInputPolicy (Q + 1) X)
    (x : Fin Q → X) (x_last : X) (z : Fin Q → Bool) (z_last : Bool) :
    directedPolicyProb π (Fin.snoc (α := fun _ ↦ X) x x_last)
        (Fin.snoc (α := fun _ ↦ Bool) z z_last) =
      directedPolicyProb (fun t ↦ π t.castSucc) x z * π (Fin.last Q) x z x_last := by
  rw [directedPolicyProb_def, Fin.prod_univ_castSucc, directedPolicyProb_def]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hx : (fun k : Fin t.castSucc.1 ↦
          Fin.snoc (α := fun _ ↦ X) x x_last ⟨k.1, k.2.trans t.castSucc.2⟩) =
        fun k : Fin t.1 ↦ x ⟨k.1, k.2.trans t.2⟩ := by
      funext k; exact snoc_castSucc_nd x x_last ⟨k.1, k.2.trans t.2⟩
    have hz : (fun k : Fin t.castSucc.1 ↦
          Fin.snoc (α := fun _ ↦ Bool) z z_last ⟨k.1, k.2.trans t.castSucc.2⟩) =
        fun k : Fin t.1 ↦ z ⟨k.1, k.2.trans t.2⟩ := by
      funext k; exact snoc_castSucc_nd z z_last ⟨k.1, k.2.trans t.2⟩
    rw [hx, hz, snoc_castSucc_nd]
  · have hx : (fun k : Fin (Fin.last Q).1 ↦
        Fin.snoc (α := fun _ ↦ X) x x_last ⟨k.1, k.2.trans (Fin.last Q).2⟩) = x := by
      funext k; exact snoc_castSucc_nd x x_last k
    have hz : (fun k : Fin (Fin.last Q).1 ↦
        Fin.snoc (α := fun _ ↦ Bool) z z_last ⟨k.1, k.2.trans (Fin.last Q).2⟩) = z := by
      funext k; exact snoc_castSucc_nd z z_last k
    rw [hx, hz, Fin.snoc_last]

/-- Canonical single-block joint probability mass function on
$\mathrm{Fin}\,M \times (\mathrm{Fin}\,Q \to X) \times (\mathrm{Fin}\,Q \to \mathrm{Bool})$
for uniform state prior, feedback channel
$K : X \to \mathrm{Fin}\,M \to \mathrm{PMF}\,\mathrm{Bool}$,
and causal directed policy $\pi$ (`\label{directed-P}`, Definition 2). -/
def blockJointPMF (M : ℕ) [NeZero M] {X : Type*} (K : X → Fin M → PMF Bool) :
    {Q : ℕ} → CausalInputPolicy Q X → PMF (Fin M × (Fin Q → X) × (Fin Q → Bool))
  | 0, _ => (PMF.uniformFintype (Fin M)).map fun s ↦ (s, Fin.elim0, Fin.elim0)
  | _ + 1, π =>
    (blockJointPMF M K (fun t ↦ π t.castSucc)).bind fun ⟨s, x_init, z_init⟩ ↦
      (π (Fin.last _) x_init z_init).bind fun x_last ↦
        (K x_last s).map fun z_last ↦
          (s, Fin.snoc x_init x_last, Fin.snoc z_init z_last)

/-- Explicit product-form evaluation of `blockJointPMF` (lines 259 and 493). -/
@[simp, grind =]
theorem blockJointPMF_apply (M : ℕ) [NeZero M] {X : Type*} (K : X → Fin M → PMF Bool) :
    ∀ {Q : ℕ} (π : CausalInputPolicy Q X) (s : Fin M) (x : Fin Q → X) (z : Fin Q → Bool),
      blockJointPMF M K π (s, x, z) =
        (M : ℝ≥0∞)⁻¹ * directedPolicyProb π x z * ∏ t : Fin Q, K (x t) s (z t)
  | 0, π, s, x, z => by
    classical
    rw [blockJointPMF, PMF.map_apply, tsum_eq_single s]
    · simp [Subsingleton.elim x Fin.elim0, Subsingleton.elim z Fin.elim0, PMF.uniformFintype_apply]
    · intro s' hs'
      simp [hs'.symm]
  | Q + 1, π, s, x, z => by
    classical
    rw [blockJointPMF, PMF.bind_apply]
    have hx_eq : Fin.snoc (Fin.init x) (x (Fin.last Q)) = x := Fin.snoc_init_self x
    have hz_eq : Fin.snoc (Fin.init z) (z (Fin.last Q)) = z := Fin.snoc_init_self z
    rw [tsum_eq_single (s, Fin.init x, Fin.init z)]
    · rw [blockJointPMF_apply M K (fun t ↦ π t.castSucc) s (Fin.init x) (Fin.init z)]
      rw [PMF.bind_apply, tsum_eq_single (x (Fin.last Q))]
      · rw [PMF.map_apply, tsum_eq_single (z (Fin.last Q))]
        · have hmatch : (s, x, z) =
              (s, Fin.snoc (Fin.init x) (x (Fin.last Q)),
                Fin.snoc (Fin.init z) (z (Fin.last Q))) := by
            rw [hx_eq, hz_eq]
          rw [ite_eq_left hmatch]
          have hdir : directedPolicyProb π x z =
              directedPolicyProb (fun t ↦ π t.castSucc) (Fin.init x) (Fin.init z) *
                π (Fin.last Q) (Fin.init x) (Fin.init z) (x (Fin.last Q)) := by
            conv_lhs => rw [← hx_eq, ← hz_eq]
            exact directedPolicyProb_snoc π (Fin.init x) (x (Fin.last Q))
              (Fin.init z) (z (Fin.last Q))
          have hk : (∏ t : Fin (Q + 1), K (x t) s (z t)) =
              (∏ t : Fin Q, K (Fin.init x t) s (Fin.init z t)) *
                K (x (Fin.last Q)) s (z (Fin.last Q)) := by
            rw [Fin.prod_univ_castSucc]; rfl
          rw [hdir, hk]
          ring
        · intro zl hzl
          have hne : (s, x, z) ≠
              (s, Fin.snoc (Fin.init x) (x (Fin.last Q)), Fin.snoc (Fin.init z) zl) := by
            intro heq
            have hz' := congrArg (fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
              p.2.2 (Fin.last Q)) heq
            simp only [Fin.snoc_last] at hz'
            exact hzl hz'.symm
          split_ifs with h
          · exact absurd h hne
          · rfl
      · intro xl hxl
        have hsum0 : (K xl s).map (fun zl ↦
            (s, Fin.snoc (Fin.init x) xl, Fin.snoc (Fin.init z) zl)) (s, x, z) = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.2 fun zl ↦ ?_
          have hne : (s, x, z) ≠ (s, Fin.snoc (Fin.init x) xl, Fin.snoc (Fin.init z) zl) := by
            intro heq
            have hx' := congrArg (fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
              p.2.1 (Fin.last Q)) heq
            simp only [Fin.snoc_last] at hx'
            exact hxl hx'.symm
          split_ifs with h
          · exact absurd h hne
          · rfl
        rw [hsum0, mul_zero]
    · rintro ⟨s', xi', zi'⟩ hne
      have hsum0 : ((π (Fin.last Q) xi' zi').bind fun xl ↦
          (K xl s').map fun zl ↦ (s', Fin.snoc xi' xl, Fin.snoc zi' zl)) (s, x, z) = 0 := by
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.2 fun xl ↦ ?_
        have hmap0 : ((K xl s').map fun zl ↦
            (s', Fin.snoc xi' xl, Fin.snoc zi' zl)) (s, x, z) = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.2 fun zl ↦ ?_
          have hne' : (s, x, z) ≠ (s', Fin.snoc xi' xl, Fin.snoc zi' zl) := by
            intro heq
            apply hne
            have hs_eq : s' = s := (congrArg Prod.fst heq).symm
            have hx_eq' : xi' = Fin.init x := by
              ext k
              have hk := congrArg (fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
                p.2.1 k.castSucc) heq
              simpa [Fin.snoc_castSucc, Fin.init] using hk.symm
            have hz_eq' : zi' = Fin.init z := by
              ext k
              have hk := congrArg (fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
                p.2.2 k.castSucc) heq
              simpa [Fin.snoc_castSucc, Fin.init] using hk.symm
            rw [hs_eq, hx_eq', hz_eq']
          split_ifs with h
          · exact absurd h hne'
          · rfl
        rw [hmap0, mul_zero]
      rw [hsum0, mul_zero]

/-- Dropping the final slot of `blockJointPMF M K π` recovers the prefix joint law
`blockJointPMF M K (fun t ↦ π t.castSucc)`. -/
lemma blockJointPMF_bind_drop_last {M Q : ℕ} [NeZero M] {X : Type*}
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy (Q + 1) X) :
    (blockJointPMF M K π).map
        (fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
          (p.1, Fin.init p.2.1, Fin.init p.2.2)) =
      blockJointPMF M K (fun t ↦ π t.castSucc) := by
  rw [blockJointPMF, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (blockJointPMF M K (fun t ↦ π t.castSucc))]
  congr 1
  funext ⟨s, xi, zi⟩
  rw [PMF.map_bind]
  have hconst : (fun xl : X ↦
      ((K xl s).map fun zl ↦ (s, Fin.snoc xi xl, Fin.snoc zi zl)).map
        fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
          (p.1, Fin.init p.2.1, Fin.init p.2.2)) =
      fun _ ↦ PMF.pure (s, xi, zi) := by
    funext xl
    rw [PMF.map_comp]
    have hfun : ((fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
        (p.1, Fin.init p.2.1, Fin.init p.2.2)) ∘
        fun zl : Bool ↦ (s, Fin.snoc xi xl, Fin.snoc zi zl)) =
        Function.const Bool (s, xi, zi) := by
      funext zl; simp only [Function.comp_def, Function.const_apply, init_snoc_nd]
    rw [hfun, PMF.map_const]
  rw [hconst, PMF.bind_const]

/-- The state marginal of `blockJointPMF` is uniform over `Fin M`. -/
@[simp, grind =]
theorem map_fst_blockJointPMF (M : ℕ) [NeZero M] {X : Type*} (K : X → Fin M → PMF Bool) :
    ∀ {Q : ℕ} (π : CausalInputPolicy Q X),
      (blockJointPMF M K π).map Prod.fst = PMF.uniformFintype (Fin M)
  | 0, π => by
    rw [blockJointPMF, PMF.map_comp]; exact PMF.map_id _
  | Q + 1, π => by
    have hstep : (blockJointPMF M K π).map Prod.fst =
        ((blockJointPMF M K π).map
          (fun p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) ↦
            (p.1, Fin.init p.2.1, Fin.init p.2.2))).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [hstep, blockJointPMF_bind_drop_last, map_fst_blockJointPMF M K (fun t ↦ π t.castSucc)]

private lemma blockJointPMF_succ_pair_real {M n : ℕ} [NeZero M] {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (πn : CausalInputPolicy (n + 1) X)
    (s : Fin M) (xh : Fin n → X) (zh : Fin n → Bool) :
    (blockJointPMF M K πn).toMeasure.real
        ((fun p ↦ p.1) ⁻¹' {s} ∩
          (fun p ↦ (Fin.init p.2.1, Fin.init p.2.2)) ⁻¹' {(xh, zh)}) =
      (blockJointPMF M K (fun t ↦ πn t.castSucc) (s, xh, zh)).toReal := by
  classical
  have hmap : (blockJointPMF M K πn).toMeasure.map
      (fun p : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) ↦
        (p.1, Fin.init p.2.1, Fin.init p.2.2)) =
      (blockJointPMF M K (fun t ↦ πn t.castSucc)).toMeasure := by
    rw [PMF.toMeasure_map (hf := Measurable.of_discrete), blockJointPMF_bind_drop_last]
  have hpre : (fun p : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) ↦
        (p.1, Fin.init (α := fun _ ↦ X) p.2.1,
          Fin.init (α := fun _ ↦ Bool) p.2.2)) ⁻¹' {(s, xh, zh)} =
      (fun p ↦ p.1) ⁻¹' {s} ∩
        (fun p : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) ↦
          (Fin.init (α := fun _ ↦ X) p.2.1,
            Fin.init (α := fun _ ↦ Bool) p.2.2)) ⁻¹' {(xh, zh)} := by
    ext ⟨s', x', z'⟩
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, Prod.mk.injEq]
  rw [← hpre, Measure.real_def,
    ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    hmap, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma blockJointPMF_succ_triple_real {M n : ℕ} [NeZero M] {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (πn : CausalInputPolicy (n + 1) X)
    (s : Fin M) (xn : X) (xh : Fin n → X) (zh : Fin n → Bool) :
    (blockJointPMF M K πn).toMeasure.real
        ((fun p ↦ p.1) ⁻¹' {s} ∩ ((fun p ↦ p.2.1 (Fin.last n)) ⁻¹' {xn} ∩
          (fun p ↦ (Fin.init p.2.1, Fin.init p.2.2)) ⁻¹' {(xh, zh)})) =
      (blockJointPMF M K (fun t ↦ πn t.castSucc) (s, xh, zh)).toReal *
        (πn (Fin.last n) xh zh xn).toReal := by
  classical
  let P := (blockJointPMF M K πn).toMeasure
  let pTrue : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) :=
    (s, Fin.snoc (α := fun _ ↦ X) xh xn, Fin.snoc (α := fun _ ↦ Bool) zh true)
  let pFalse : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) :=
    (s, Fin.snoc (α := fun _ ↦ X) xh xn, Fin.snoc (α := fun _ ↦ Bool) zh false)
  have hpre : ((fun p : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) ↦ p.1) ⁻¹' {s} ∩
      ((fun p ↦ p.2.1 (Fin.last n)) ⁻¹' {xn} ∩
        (fun p ↦ (Fin.init p.2.1, Fin.init p.2.2)) ⁻¹' {(xh, zh)})) = {pTrue, pFalse} := by
    ext ⟨s', x', z'⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_insert_iff, Prod.mk.injEq,
      pTrue, pFalse]
    constructor
    · rintro ⟨rfl, hxn, hxh, hzh⟩
      have hx_eq : x' = Fin.snoc xh xn := by
        conv_lhs => rw [← Fin.snoc_init_self x', hxh, hxn]
      have hz_eq : z' = Fin.snoc zh (z' (Fin.last n)) := by
        conv_lhs => rw [← Fin.snoc_init_self z', hzh]
      cases hz_last : z' (Fin.last n)
      · right; exact ⟨rfl, hx_eq, by simpa [hz_last] using hz_eq⟩
      · left; exact ⟨rfl, hx_eq, by simpa [hz_last] using hz_eq⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        exact ⟨rfl, by simp, by simp [Fin.init_snoc], by simp [Fin.init_snoc]⟩
  have hne : pTrue ≠ pFalse := by
    intro h
    have hb := congrArg (fun p : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) ↦
      p.2.2 (Fin.last n)) h
    simp [pTrue, pFalse, Fin.snoc_last] at hb
  have hm : P.real {pTrue, pFalse} = P.real {pTrue} + P.real {pFalse} := by
    rw [← Set.singleton_union]
    exact measureReal_union (Set.disjoint_singleton.2 hne) (measurableSet_singleton _)
  rw [hpre, hm, Measure.real, Measure.real,
    (blockJointPMF M K πn).toMeasure_apply_singleton _ (measurableSet_singleton _),
    (blockJointPMF M K πn).toMeasure_apply_singleton _ (measurableSet_singleton _)]
  dsimp only [pTrue, pFalse]
  rw [blockJointPMF_apply, blockJointPMF_apply, directedPolicyProb_snoc, directedPolicyProb_snoc]
  have hprod : ∀ zb : Bool,
      (∏ t : Fin (n + 1), K (Fin.snoc (α := fun _ ↦ X) xh xn t) s
          (Fin.snoc (α := fun _ ↦ Bool) zh zb t)) =
        (∏ t : Fin n, K (xh t) s (zh t)) * K xn s zb := fun zb ↦ by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · exact Finset.prod_congr rfl fun t _ ↦ by rw [snoc_castSucc_nd, snoc_castSucc_nd]
    · rw [Fin.snoc_last, Fin.snoc_last]
  rw [hprod true, hprod false]
  have hp_init := congrArg ENNReal.toReal
    (blockJointPMF_apply M K (fun t ↦ πn t.castSucc) s xh zh)
  have hsumK : (K xn s true).toReal + (K xn s false).toReal = 1 := by
    simpa [Fintype.sum_bool] using (K xn s).sum_toReal_eq_one
  simp_rw [ENNReal.toReal_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hp_init
  rw [hp_init]
  calc ((M : ℝ≥0∞)⁻¹).toReal * ((directedPolicyProb (fun t ↦ πn t.castSucc) xh zh).toReal *
          (πn (Fin.last n) xh zh xn).toReal) *
        ((∏ t : Fin n, K (xh t) s (zh t)).toReal * (K xn s true).toReal) +
      ((M : ℝ≥0∞)⁻¹).toReal * ((directedPolicyProb (fun t ↦ πn t.castSucc) xh zh).toReal *
          (πn (Fin.last n) xh zh xn).toReal) *
        ((∏ t : Fin n, K (xh t) s (zh t)).toReal * (K xn s false).toReal)
      = ((M : ℝ≥0∞)⁻¹).toReal * (directedPolicyProb (fun t ↦ πn t.castSucc) xh zh).toReal *
          (∏ t : Fin n, K (xh t) s (zh t)).toReal * (πn (Fin.last n) xh zh xn).toReal *
          ((K xn s true).toReal + (K xn s false).toReal) := by ring
    _ = ((M : ℝ≥0∞)⁻¹).toReal * (directedPolicyProb (fun t ↦ πn t.castSucc) xh zh).toReal *
          (∏ t : Fin n, K (xh t) s (zh t)).toReal * (πn (Fin.last n) xh zh xn).toReal := by
          rw [hsumK, mul_one]

/-- **Causal conditional independence `S ⟂ X_j | (X^{<j}, Z^{<j})` (line 225)**: under
`blockJointPMF M K π`, at every slot `j : Fin Q`,
`condMutualInfoRVReal S (X j) (X_{<j}, Z_{<j}) = 0`. -/
theorem blockJointPMF_condIndep_state_input {M Q : ℕ} [NeZero M] {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (π : CausalInputPolicy Q X) (j : Fin Q) :
    let P := (blockJointPMF M K π).toMeasure
    condMutualInfoRVReal (fun p ↦ p.1) (fun p ↦ p.2.1 j)
      (fun p ↦ (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans j.2⟩,
        fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans j.2⟩)) P = 0 := by
  classical
  suffices hgen : ∀ (n : ℕ) (hn : n ≤ Q) (hj : j.1 < n) (πn : CausalInputPolicy n X),
      let Pn := (blockJointPMF M K πn).toMeasure
      condMutualInfoRVReal (fun p ↦ p.1) (fun p ↦ p.2.1 ⟨j.1, hj⟩)
        (fun p ↦ (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans hj⟩,
          fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans hj⟩)) Pn = 0 from
    hgen Q le_rfl j.2 π
  intro n
  induction n with
  | zero => intro _ hj; omega
  | succ n ih =>
    intro hn hj πn
    by_cases hlast : j.1 = n
    · subst hlast
      let P_succ := (blockJointPMF M K πn).toMeasure
      let S_fn : Fin M × (Fin (j.1 + 1) → X) × (Fin (j.1 + 1) → Bool) → Fin M := fun p ↦ p.1
      let Xn_fn : Fin M × (Fin (j.1 + 1) → X) × (Fin (j.1 + 1) → Bool) → X :=
        fun p ↦ p.2.1 (Fin.last j.1)
      let H_fn : Fin M × (Fin (j.1 + 1) → X) × (Fin (j.1 + 1) → Bool) →
          (Fin j.1 → X) × (Fin j.1 → Bool) := fun p ↦ (Fin.init p.2.1, Fin.init p.2.2)
      change condMutualInfoRVReal S_fn Xn_fn H_fn P_succ = 0
      rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      intro s xn ⟨xh, zh⟩
      have hpart : ∀ A : Set (Fin M × (Fin (j.1 + 1) → X) × (Fin (j.1 + 1) → Bool)),
          P_succ.real A = ∑ s' : Fin M, P_succ.real (S_fn ⁻¹' {s'} ∩ A) := fun A ↦ by
        have hdisj : Pairwise fun s₁ s₂ : Fin M ↦
            Disjoint (S_fn ⁻¹' {s₁} ∩ A) (S_fn ⁻¹' {s₂} ∩ A) :=
          fun _ _ hs ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦ hs (hp₁.1.symm.trans hp₂.1)
        have hunion : (⋃ s' : Fin M, S_fn ⁻¹' {s'} ∩ A) = A := by ext p; simp [S_fn]
        conv_lhs => rw [← hunion]
        rw [measureReal_iUnion_fintype hdisj (fun _ ↦ MeasurableSet.of_discrete)]
      have h_pair := blockJointPMF_succ_pair_real K πn s xh zh
      have h_triple := blockJointPMF_succ_triple_real K πn s xn xh zh
      have h_XH : P_succ.real (Xn_fn ⁻¹' {xn} ∩ H_fn ⁻¹' {(xh, zh)}) =
          (πn (Fin.last j.1) xh zh xn).toReal * P_succ.real (H_fn ⁻¹' {(xh, zh)}) := by
        rw [hpart (Xn_fn ⁻¹' {xn} ∩ H_fn ⁻¹' {(xh, zh)}), hpart (H_fn ⁻¹' {(xh, zh)}),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [blockJointPMF_succ_triple_real K πn s' xn xh zh,
          blockJointPMF_succ_pair_real K πn s' xh zh, mul_comm]
      rw [h_triple, h_pair, h_XH]
      ring
    · have hj' : j.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) hlast
      let proj : Fin M × (Fin (n + 1) → X) × (Fin (n + 1) → Bool) →
          Fin M × (Fin n → X) × (Fin n → Bool) :=
        fun p ↦ (p.1, Fin.init p.2.1, Fin.init p.2.2)
      have hmap : (blockJointPMF M K πn).toMeasure.map proj =
          (blockJointPMF M K (fun t ↦ πn t.castSucc)).toMeasure := by
        rw [PMF.toMeasure_map (hf := Measurable.of_discrete), blockJointPMF_bind_drop_last]
      have hih := ih (Nat.le_of_succ_le hn) hj' (fun t ↦ πn t.castSucc)
      dsimp only at hih ⊢
      rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
        condEntropyRVReal_def] at hih ⊢
      have h1 : (blockJointPMF M K πn).toMeasure.map (fun p ↦
            (p.1, (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans hj⟩,
              fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans hj⟩))) =
          (blockJointPMF M K (fun t ↦ πn t.castSucc)).toMeasure.map (fun p ↦
            (p.1, (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans hj'⟩,
              fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans hj'⟩))) := by
        rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      have h2 : (blockJointPMF M K πn).toMeasure.map (fun p ↦
            (p.2.1 ⟨j.1, hj⟩, (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans hj⟩,
              fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans hj⟩))) =
          (blockJointPMF M K (fun t ↦ πn t.castSucc)).toMeasure.map (fun p ↦
            (p.2.1 ⟨j.1, hj'⟩, (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans hj'⟩,
              fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans hj'⟩))) := by
        rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      have h3 : (blockJointPMF M K πn).toMeasure.map (fun p ↦
            ((p.1, p.2.1 ⟨j.1, hj⟩), (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans hj⟩,
              fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans hj⟩))) =
          (blockJointPMF M K (fun t ↦ πn t.castSucc)).toMeasure.map (fun p ↦
            ((p.1, p.2.1 ⟨j.1, hj'⟩), (fun k : Fin j.1 ↦ p.2.1 ⟨k.1, k.2.trans hj'⟩,
              fun k : Fin j.1 ↦ p.2.2 ⟨k.1, k.2.trans hj'⟩))) := by
        rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      simpa only [h1, h2, h3] using hih

/-- Per-block state estimator $e_i : \mathcal{W} \times \mathcal{Z}^{\mathsf{Q}} \to
\widehat{\mathcal{S}}$ for $i \in \mathrm{Fin}\,\ell$
(Definition 1, lines 234–244). -/
abbrev PerBlockEstimator (ℓ Q : ℕ) (W S_hat : Type*) : Type _ :=
  Fin ℓ → W → (Fin Q → Bool) → S_hat

/-- Product joint probability mass function across $\ell$ i.i.d. state coherence blocks
(Equation (1) multi-block product, lines 200–203). -/
def multiBlockJointPMF {ℓ Q : ℕ} (M : ℕ) [NeZero M] {X : Type*} (K : X → Fin M → PMF Bool)
    (πs : Fin ℓ → CausalInputPolicy Q X) :
    PMF (Fin ℓ → Fin M × (Fin Q → X) × (Fin Q → Bool)) :=
  PMF.pi fun i ↦ blockJointPMF M K (πs i)

private lemma map_eval_pmf_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : ∀ i, PMF (α i)) (i : ι) :
    (PMF.pi p).map (fun ω ↦ ω i) = p i := by
  classical
  ext a
  rw [PMF.map_apply]
  let e : (∀ j, α j) ≃ α i × (∀ j : {j // j ≠ i}, α j) :=
    { toFun := fun ω ↦ (ω i, fun j ↦ ω j.1)
      invFun := fun ⟨ai, r⟩ j ↦ if hj : j = i then hj ▸ ai else r ⟨j, hj⟩
      left_inv := fun ω ↦ by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨ai, r⟩ ↦ by
        ext x
        · simp
        · have hx : x.1 ≠ i := x.2
          simp [hx] }
  rw [← e.symm.tsum_eq, _root_.tsum_prod', tsum_eq_single a]
  · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte]
    have hprod : ∀ r : ∀ j : {j // j ≠ i}, α j,
        PMF.pi p (fun j ↦ if hj : j = i then hj ▸ a else r ⟨j, hj⟩) =
          p i a * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) r := by
      intro r
      rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte]
      congr 1
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.1 hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩, by ext; rfl⟩)
        (fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1])
    simp_rw [hprod, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  · intro a' ha'
    refine tsum_eq_zero_iff.2 fun r ↦ ?_
    have hi : e.symm (a', r) i = a' := by simp [e]
    simp [hi, ha'.symm]

/-- Single-block sensing rate $I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})$
under causal directed policy $\pi$. -/
def blockSensingRate (M : ℕ) [NeZero M] {Q : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy Q X) : ℝ :=
  condMutualInfoRVReal (fun p ↦ p.1) (fun p ↦ p.2.2) (fun p ↦ p.2.1)
    (blockJointPMF M K π).toMeasure

/-- Definitional unfolding of `blockSensingRate`. -/
lemma blockSensingRate_def (M : ℕ) [NeZero M] {Q : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy Q X) :
    blockSensingRate M K π =
      condMutualInfoRVReal (fun p ↦ p.1) (fun p ↦ p.2.2) (fun p ↦ p.2.1)
        (blockJointPMF M K π).toMeasure := rfl

/-- Multi-block sensing rate $\Upsilon = \frac{1}{\ell} \sum_{i=1}^\ell I(\underline{S}_i;
Z_i^{\mathsf{Q}} \mid \underline{X}_i^{\mathsf{Q}})$ over $\ell$ i.i.d. coherence blocks
(Definition 2, Equation (4), line 250). -/
def multiBlockSensingRate {ℓ Q : ℕ} (M : ℕ) [NeZero M] {X : Type*} [Fintype X] [MeasurableSpace X]
    (K : X → Fin M → PMF Bool) (πs : Fin ℓ → CausalInputPolicy Q X) : ℝ :=
  (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, condMutualInfoRVReal
    (fun ω ↦ (ω i).1) (fun ω ↦ (ω i).2.2) (fun ω ↦ (ω i).2.1)
    (multiBlockJointPMF M K πs).toMeasure

/-- **Multi-block to average single-block reduction (lines 306–309)**: under i.i.d. block
states, `multiBlockSensingRate` equals the average of `blockSensingRate` across the $\ell$
blocks. -/
theorem multiBlockSensingRate_eq_avg_blockSensingRate {ℓ Q : ℕ} (M : ℕ) [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] (K : X → Fin M → PMF Bool)
    (πs : Fin ℓ → CausalInputPolicy Q X) :
    multiBlockSensingRate M K πs = (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, blockSensingRate M K (πs i) := by
  classical
  rw [multiBlockSensingRate]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmap : (multiBlockJointPMF M K πs).toMeasure.map (fun ω ↦ ω i) =
      (blockJointPMF M K (πs i)).toMeasure := by
    rw [PMF.toMeasure_map (hf := Measurable.of_discrete)]
    exact congrArg PMF.toMeasure (map_eval_pmf_pi (fun j ↦ blockJointPMF M K (πs j)) i)
  rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, blockSensingRate_def, condMutualInfoRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def]
  have hf1 : (multiBlockJointPMF M K πs).toMeasure.map (fun ω ↦ ((ω i).1, (ω i).2.1)) =
      (blockJointPMF M K (πs i)).toMeasure.map (fun p ↦ (p.1, p.2.1)) := by
    rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hf2 : (multiBlockJointPMF M K πs).toMeasure.map (fun ω ↦ ((ω i).2.2, (ω i).2.1)) =
      (blockJointPMF M K (πs i)).toMeasure.map (fun p ↦ (p.2.2, p.2.1)) := by
    rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hf3 : (multiBlockJointPMF M K πs).toMeasure.map
        (fun ω ↦ (((ω i).1, (ω i).2.2), (ω i).2.1)) =
      (blockJointPMF M K (πs i)).toMeasure.map (fun p ↦ ((p.1, p.2.2), p.2.1)) := by
    rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  rw [hf1, hf2, hf3]

/-- Marginal per-slot input cost admissibility set
$\mathcal{B} = \{ \pi \mid \forall j \in \mathrm{Fin}\,Q,\ \mathbb{E}_{\pi}[b(\underline{X}_j)]
\le B \}$ (Definition 2, line 262). -/
def admissibleMarginalPolicies (M Q : ℕ) [NeZero M] {X : Type*} [Fintype X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ) : Set (CausalInputPolicy Q X) :=
  {π | ∀ j : Fin Q,
    ∑ p : Fin M × (Fin Q → X) × (Fin Q → Bool),
      (blockJointPMF M K π p).toReal * b (p.2.1 j) ≤ B}

/-- Membership characterization for `admissibleMarginalPolicies`. -/
@[simp, grind =]
lemma mem_admissibleMarginalPolicies_iff (M Q : ℕ) [NeZero M] {X : Type*} [Fintype X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ) (π : CausalInputPolicy Q X) :
    π ∈ admissibleMarginalPolicies M Q K b B ↔
      ∀ j : Fin Q,
        ∑ p : Fin M × (Fin Q → X) × (Fin Q → Bool),
          (blockJointPMF M K π p).toReal * b (p.2.1 j) ≤ B := Iff.rfl

/-- Single-block sensing capacity $\Omega(B, \mathsf{Q}) =
\sup_{\pi \in \mathcal{B}} I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})$
(Definition 2, and Equation (6)). -/
def sensingCapacity (M Q : ℕ) [NeZero M] {X : Type*} [Fintype X] [MeasurableSpace X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ) : ℝ :=
  sSup {R : ℝ | ∃ π ∈ admissibleMarginalPolicies M Q K b B, R = blockSensingRate M K π}

/-- Definitional unfolding of `sensingCapacity`. -/
lemma sensingCapacity_def (M Q : ℕ) [NeZero M] {X : Type*} [Fintype X] [MeasurableSpace X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ) :
    sensingCapacity M Q K b B =
      sSup {R : ℝ | ∃ π ∈ admissibleMarginalPolicies M Q K b B, R = blockSensingRate M K π} := rfl

/-- Any block-policy sequence in `admissibleMarginalPolicies M Q K b B` achieves at most
`sensingCapacity M Q K b B`. -/
theorem multiBlockSensingRate_le_sensingCapacity {ℓ Q : ℕ} (hℓ : 0 < ℓ) (M : ℕ) [NeZero M]
    {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ) (πs : Fin ℓ → CausalInputPolicy Q X)
    (hπs : ∀ i, πs i ∈ admissibleMarginalPolicies M Q K b B) :
    multiBlockSensingRate M K πs ≤ sensingCapacity M Q K b B := by
  have hbdd : BddAbove
      {R : ℝ | ∃ π ∈ admissibleMarginalPolicies M Q K b B, R = blockSensingRate M K π} := by
    refine ⟨Real.log M, ?_⟩
    rintro _ ⟨π, -, rfl⟩
    let P := (blockJointPMF M K π).toMeasure
    have h1 : blockSensingRate M K π = condEntropyRVReal (fun p ↦ p.1) (fun p ↦ p.2.1) P -
        condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.2, p.2.1)) P := by
      rw [blockSensingRate_def, condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have h2 : condEntropyRVReal (fun p ↦ p.1) (fun p ↦ p.2.1) P ≤ Real.log M := by
      have hle := condEntropyRVReal_le_shannonEntropyRVReal (U := fun p ↦ p.1)
        (V := fun p ↦ p.2.1) (P := P) Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable
      have hS : shannonEntropyRVReal (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1) P =
          Real.log M := by
        rw [shannonEntropyRVReal_def, PMF.toMeasure_map (hf := Measurable.of_discrete),
          map_fst_blockJointPMF, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def]
        have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
        simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Real.negMulLog, Real.log_inv, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        field_simp [hM]
      exact hle.trans_eq hS
    have hnn := condEntropyRVReal_nonneg (fun p ↦ p.1) (fun p ↦ (p.2.2, p.2.1)) P
    linarith
  rw [multiBlockSensingRate_eq_avg_blockSensingRate]
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hle_i : ∀ i : Fin ℓ, blockSensingRate M K (πs i) ≤ sensingCapacity M Q K b B := fun i ↦
    le_csSup hbdd ⟨πs i, hπs i, rfl⟩
  calc (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, blockSensingRate M K (πs i)
      ≤ (ℓ : ℝ)⁻¹ * ∑ _ : Fin ℓ, sensingCapacity M Q K b B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle_i i) (by positivity)
    _ = sensingCapacity M Q K b B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hℓ_pos.ne', one_mul]

/-- **Equivalence of multi-block sensing capacity (Definition 2, Equation (5)) and single-block
sensing capacity (Equation (6))** for any $\ell > 0$. -/
theorem sensingCapacity_eq_sSup_multiBlock {ℓ Q : ℕ} (hℓ : 0 < ℓ) (M : ℕ) [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ)
    (hB : (admissibleMarginalPolicies M Q K b B).Nonempty) :
    sSup {R : ℝ | ∃ πs : Fin ℓ → CausalInputPolicy Q X,
      (∀ i, πs i ∈ admissibleMarginalPolicies M Q K b B) ∧
        R = multiBlockSensingRate M K πs} =
      sensingCapacity M Q K b B := by
  obtain ⟨π₀, hπ₀⟩ := hB
  have hne : {R : ℝ | ∃ πs : Fin ℓ → CausalInputPolicy Q X,
      (∀ i, πs i ∈ admissibleMarginalPolicies M Q K b B) ∧
        R = multiBlockSensingRate M K πs}.Nonempty :=
    ⟨_, fun _ ↦ π₀, fun _ ↦ hπ₀, rfl⟩
  refine le_antisymm (csSup_le hne ?_) (csSup_le ⟨_, π₀, hπ₀, rfl⟩ ?_)
  · rintro _ ⟨πs, hπs, rfl⟩
    exact multiBlockSensingRate_le_sensingCapacity hℓ M K b B πs hπs
  · rintro _ ⟨π, hπ, rfl⟩
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
    have hconst : multiBlockSensingRate M K (fun _ : Fin ℓ ↦ π) = blockSensingRate M K π := by
      rw [multiBlockSensingRate_eq_avg_blockSensingRate, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hℓ_pos.ne', one_mul]
    have hbdd_m : BddAbove {R : ℝ | ∃ πs : Fin ℓ → CausalInputPolicy Q X,
        (∀ i, πs i ∈ admissibleMarginalPolicies M Q K b B) ∧
          R = multiBlockSensingRate M K πs} := by
      refine ⟨sensingCapacity M Q K b B, ?_⟩
      rintro _ ⟨πs, hπs, rfl⟩
      exact multiBlockSensingRate_le_sensingCapacity hℓ M K b B πs hπs
    exact hconst ▸ le_csSup hbdd_m ⟨fun _ ↦ π, fun _ ↦ hπ, rfl⟩

end DirectedPoliciesAndCapacity

end Papers.arxiv_2508_20997

end
