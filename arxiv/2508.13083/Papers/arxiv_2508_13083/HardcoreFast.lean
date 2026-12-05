module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Papers.arxiv_2508_13083.HardcoreRouting
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast `Θ̃(1)`-Round Congested Clique `n`-Sampling for the Hardcore Model

This module proves the Hardcore Fast `n`-Sampling Theorem (Section 3.2, line 263 of Joshua Z.
Sobel, *Congested Clique Counting for Local Gibbs Distributions*, `arXiv:2508.13083`)
unconditionally under standard Lean axioms.

Combining the explicit two-hop Valiant routing protocol `hardcoreFastBatchProt` from
`HardcoreRouting.lean` with four multiplicative Chernoff + union bounds shows that all hop-1 and
hop-2 link loads stay bounded by `M_cap = ⌈8 · T + 9 · log(4 · n² / η)⌉` with probability at
least `1 - η`, giving exact simulation of all `n` chains in `2 · T · M_cap = Õ(1)` rounds.

## Main results

* `Papers.arxiv_2508_13083.hardcoreFastBatchProt_dist_le`: general multi-fugacity routing failure
  bound `≤ η` (reused by `HardcoreCounting.lean`).
* `Papers.arxiv_2508_13083.hardcoreFastNSampling` (**Hardcore Fast `n`-Sampling Theorem**,
  Section 3.2, line 263): `Θ̃(1)`-round `n`-sampling protocol matching `n` exact `T`-step hardcore
  MH chains with failure probability at most `1 / n²` and total variation distance at most
  `1 / n² + n · δ` to `n` i.i.d. hardcore Gibbs samples whenever `λ ≤ α / (Δ - 1)` (`α < 1`,
  `Δ ≥ 2`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Chernoff Tail Wrapper and Coupling Helpers -/

section ProbHelpers

private theorem toOuterMeasure_toReal_le_one {α : Type*} (p : PMF α) (S : Set α) :
    (p.toOuterMeasure S).toReal ≤ 1 := by
  have h1 : p.toOuterMeasure S ≤ p.toOuterMeasure Set.univ :=
    p.toOuterMeasure.mono (Set.subset_univ _)
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simp [p.tsum_coe]
  rw [huniv] at h1
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1

private theorem chernoff_two_mul_add_three_log {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, score i a ∈ Set.Icc 0 1)
    {μ L : ℝ} (hμ0 : 0 ≤ μ) (hL0 : 0 ≤ L)
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) :
    ((pi p).toOuterMeasure {x | 2 * μ + 3 * L ≤ ∑ i, score i (x i)}).toReal ≤
      Real.exp (-L) := by
  classical
  by_cases hμpos : 0 < μ
  · set δ : ℝ := 1 + 3 * L / μ
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
    have hval : (1 + δ) * μ = 2 * μ + 3 * L := by
      dsimp only [δ]; field_simp; ring
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score
      (fun i a _ ↦ hscore i a) hμ hδ0
    rw [hval] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff, le_div_iff₀ (by linarith : 0 < 2 + δ)]
    have hδμ : δ * μ = μ + 3 * L := by dsimp only [δ]; field_simp
    have h1 : δ ^ 2 * μ = δ * (δ * μ) := by ring
    rw [h1, hδμ]
    have hδ1 : 1 ≤ δ := by
      dsimp only [δ]
      linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hL0) hμpos.le]
    nlinarith
  · have hμzero : μ = 0 := le_antisymm (le_of_not_gt hμpos) hμ0
    subst hμzero
    by_cases hLpos : 0 < L
    · have hzero : (pi p).toOuterMeasure {x | 2 * 0 + 3 * L ≤ ∑ i, score i (x i)} = 0 := by
        rw [PMF.toOuterMeasure_apply_fintype]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : x ∈ {y | 2 * 0 + 3 * L ≤ ∑ i, score i (y i)}
        · rw [Set.indicator_of_mem hx]
          by_contra hne
          have hsupp : ∀ i, x i ∈ (p i).support :=
            (mem_support_pi_iff p x).mp ((PMF.mem_support_iff (pi p) x).mpr hne)
          have hsum0 : ∑ i, ∑ a, (p i a).toReal * score i a = 0 := by
            refine le_antisymm hμ ?_
            exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦
              mul_nonneg ENNReal.toReal_nonneg (hscore i a).1
          have hterm0 : ∀ i, score i (x i) = 0 := by
            intro i
            have hi0 : ∑ a, (p i a).toReal * score i a = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
                Finset.sum_nonneg fun a _ ↦
                  mul_nonneg ENNReal.toReal_nonneg (hscore j a).1).mp hsum0 i (Finset.mem_univ i)
            have hxa0 : (p i (x i)).toReal * score i (x i) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
                mul_nonneg ENNReal.toReal_nonneg (hscore i a).1).mp hi0 (x i) (Finset.mem_univ _)
            have hppos : 0 < (p i (x i)).toReal :=
              ENNReal.toReal_pos ((PMF.mem_support_iff (p i) (x i)).mp (hsupp i))
                (PMF.apply_ne_top (p i) (x i))
            exact (mul_eq_zero.mp hxa0).resolve_left hppos.ne'
          have hxs0 : ∑ i, score i (x i) = 0 := Finset.sum_eq_zero fun i _ ↦ hterm0 i
          have hx' : 2 * 0 + 3 * L ≤ ∑ i, score i (x i) := hx
          linarith
        · exact Set.indicator_of_notMem hx _
      rw [hzero, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
    · have hLzero : L = 0 := le_antisymm (le_of_not_gt hLpos) hL0
      subst hLzero
      rw [neg_zero, Real.exp_zero]
      exact toOuterMeasure_toReal_le_one _ _

private theorem dist_map_le_prob_ne {α β : Type*} [Fintype β]
    (μ : PMF α) (f g : α → β) :
    dist (μ.map f) (μ.map g) ≤ (μ.toOuterMeasure {x | f x ≠ g x}).toReal := by
  classical
  let c : PMF (β × β) := μ.map fun x ↦ (f x, g x)
  have hc : CoupledWithin (μ.map f) (μ.map g) (μ.toOuterMeasure {x | f x ≠ g x}) := by
    refine ⟨c, ?_, ?_, ?_⟩
    · dsimp only [c]; rw [PMF.map_comp]; rfl
    · dsimp only [c]; rw [PMF.map_comp]; rfl
    · dsimp only [c]
      rw [PMF.toOuterMeasure_map_apply]
      exact le_rfl
  exact hc.dist_le (toOuterMeasure_ne_top _ _)

private theorem toOuterMeasure_toReal_bind_of_le {α β : Type*} [Finite α]
    (p : PMF α) (q : α → PMF β) (S : Set β) (E : Set α) {r : ℝ}
    (hr : 0 ≤ r) (hbound : ∀ a ∈ E, ((q a).toOuterMeasure S).toReal ≤ r) :
    ((p.bind q).toOuterMeasure S).toReal ≤
      (p.toOuterMeasure Eᶜ).toReal + r := by
  classical
  let _ := Fintype.ofFinite α
  have hsplit : (p.bind q).toOuterMeasure S =
      ∑ a : α, p a * (q a).toOuterMeasure S := by
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  rw [hsplit, ENNReal.toReal_sum (fun a _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p a) (toOuterMeasure_ne_top (q a) S))]
  simp_rw [ENNReal.toReal_mul]
  calc
    ∑ a : α, (p a).toReal * ((q a).toOuterMeasure S).toReal
      ≤ ∑ a : α, ((if a ∈ E then (0 : ℝ) else (p a).toReal) + (p a).toReal * r) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        by_cases ha : a ∈ E
        · rw [ite_eq_left ha, zero_add]
          exact mul_le_mul_of_nonneg_left (hbound a ha) ENNReal.toReal_nonneg
        · rw [ite_eq_right ha]
          have hle1 : ((q a).toOuterMeasure S).toReal ≤ 1 := toOuterMeasure_toReal_le_one (q a) S
          have h1 : (p a).toReal * ((q a).toOuterMeasure S).toReal ≤ (p a).toReal := by
            simpa using mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
          have h2 : 0 ≤ (p a).toReal * r := mul_nonneg ENNReal.toReal_nonneg hr
          linarith
    _ = (∑ a : α, if a ∈ E then (0 : ℝ) else (p a).toReal) +
          (∑ a : α, (p a).toReal) * r := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (p.toOuterMeasure Eᶜ).toReal + r := by
        congr 1
        · rw [PMF.toOuterMeasure_apply_fintype,
            ENNReal.toReal_sum (fun a _ ↦ by
              by_cases ha : a ∈ Eᶜ
              · rw [Set.indicator_of_mem ha]; exact PMF.apply_ne_top p a
              · rw [Set.indicator_of_notMem ha]; simp)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a ∈ E
          · have hnot : a ∉ Eᶜ := fun h ↦ h ha
            rw [ite_eq_left ha, Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
          · have hmem : a ∈ Eᶜ := ha
            rw [ite_eq_right ha, Set.indicator_of_mem hmem]
        · rw [sum_toReal, one_mul]

private theorem toOuterMeasure_biUnion_finset_toReal_le {α ι : Type*} (μ : PMF α)
    (s : Finset ι) (f : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal := by
  have h1 : μ.toOuterMeasure (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.toOuterMeasure (f i) :=
    MeasureTheory.measure_biUnion_finset_le s f
  have hne : ∑ i ∈ s, μ.toOuterMeasure (f i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top μ (f i)
  calc
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal
      ≤ (∑ i ∈ s, μ.toOuterMeasure (f i)).toReal := ENNReal.toReal_mono hne h1
    _ = ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal :=
        ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top μ (f i)

end ProbHelpers

/-! ### Four Chernoff Bounds and Union Bound on `¬ GoodRouting` -/

section Concentration

private theorem prob_isActiveChain_le {n T : ℕ} {lamVec : Fin n → ℝ≥0} {p : ℝ≥0}
    (hp : p ≤ 1) {lamMax : ℝ} (hlam : ∀ ch, (lamVec ch : ℝ) ≤ lamMax) (ch : Fin n) :
    let q : PMF (Fin T → Option Bool) := pi fun _ : Fin T ↦ hcPropPMF (lamVec ch) p
    (∑ σ : Fin T → Option Bool,
      (q σ).toReal * (if ∃ t : Fin T, σ t = some true then (1 : ℝ) else 0)) ≤
      (T : ℝ) * lamMax := by
  intro q
  have h1 :
      (∑ σ : Fin T → Option Bool,
        (q σ).toReal * (if ∃ t : Fin T, σ t = some true then (1 : ℝ) else 0)) ≤
      ∑ σ : Fin T → Option Bool,
        (q σ).toReal * ∑ t : Fin T, (if σ t = some true then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hex : ∃ t : Fin T, σ t = some true
    · rw [ite_eq_left hex]
      rcases hex with ⟨t₀, ht₀⟩
      calc
        (1 : ℝ) = if σ t₀ = some true then (1 : ℝ) else 0 := by simp [ht₀]
        _ ≤ ∑ t : Fin T, if σ t = some true then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun t : Fin T ↦ if σ t = some true then (1 : ℝ) else 0)
              (fun t _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ t₀)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num
  have h2 :
      (∑ σ : Fin T → Option Bool,
        (q σ).toReal * ∑ t : Fin T, (if σ t = some true then (1 : ℝ) else 0)) =
      ∑ t : Fin T, ∑ σ : Fin T → Option Bool,
        (q σ).toReal * (if σ t = some true then (1 : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [h2] at h1
  refine h1.trans ?_
  calc
    (∑ t : Fin T, ∑ σ : Fin T → Option Bool,
        (q σ).toReal * (if σ t = some true then (1 : ℝ) else 0))
      = ∑ t : Fin T, ∑ a : Option Bool,
          (hcPropPMF (lamVec ch) p a).toReal * (if a = some true then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact Cslib.Probability.PMF.sum_pi_mul_eval
          (fun _ : Fin T ↦ hcPropPMF (lamVec ch) p) t (fun a ↦ if a = some true then (1 : ℝ) else 0)
    _ = ∑ _t : Fin T, (hcPropPMF (lamVec ch) p (some true)).toReal := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_eq_single (some true)]
        · simp
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ ≤ ∑ _t : Fin T, lamMax := Finset.sum_le_sum fun _ _ ↦
        (hcPropPMF_some_true_toReal_le (lamVec ch) hp).trans (hlam ch)
    _ = (T : ℝ) * lamMax := by simp

private theorem prob_not_goodRouting_le {n T M_cap : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) {α η : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hη : 0 < η) (hη1 : η ≤ 1)
    {lamVec : Fin n → ℝ≥0} {p : ℝ≥0} (hp : p ≤ 1)
    (hlam : ∀ ch, (lamVec ch : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1))
    (hM : 8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η) ≤ (M_cap : ℝ)) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let propDist : PMF (Fin n → Fin T → Fin n → Option Bool) :=
      pi fun _ : Fin n ↦ pi fun _ : Fin T ↦ pi fun ch : Fin n ↦ hcPropPMF (lamVec ch) p
    let relDist : PMF (Fin n → Fin n → Fin n → Fin n) :=
      pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ uniformOfFintype (Fin n)
    let joint : PMF ((Fin n → Fin T → Fin n → Option Bool) × (Fin n → Fin n → Fin n → Fin n)) :=
      propDist.bind fun σ ↦ relDist.map (σ, ·)
    (joint.toOuterMeasure {sr | ¬ GoodRouting G sr.1 sr.2 M_cap}).toReal ≤ η := by
  classical
  intro _ propDist relDist joint
  set L : ℝ := Real.log (4 * (n : ℝ) ^ 2 / η)
  set C : ℝ := 4 * (T : ℝ) + 3 * L
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have harg4 : (4 : ℝ) ≤ 4 * (n : ℝ) ^ 2 / η := by
    rw [le_div_iff₀ hη]
    have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hLnonneg : 0 ≤ L := Real.log_nonneg (by linarith)
  have hCnonneg : 0 ≤ C := by dsimp only [C]; positivity
  have hexpL : Real.exp (-L) = η / (4 * (n : ℝ) ^ 2) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hΔR : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hΔlam : (G.maxDegree : ℝ) * (α / ((G.maxDegree : ℝ) - 1)) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < (G.maxDegree : ℝ) - 1)]
    nlinarith
  set lamMax : ℝ := α / ((G.maxDegree : ℝ) - 1)
  have hlamMax0 : 0 ≤ lamMax := div_nonneg hα0 (by linarith)
  let flatProp : (Fin n → Fin T → Fin n → Option Bool) ≃ (Fin n × Fin n → Fin T → Option Bool) :=
    { toFun := fun σ vc t ↦ σ vc.1 t vc.2
      invFun := fun τ v t ch ↦ τ (v, ch) t
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let qProp : Fin n × Fin n → PMF (Fin T → Option Bool) :=
    fun vc ↦ pi fun _ : Fin T ↦ hcPropPMF (lamVec vc.2) p
  have hflatProp : propDist.map flatProp = pi qProp := by
    ext τ
    rw [PMF.map_apply, tsum_eq_single (flatProp.symm τ)]
    · rw [ite_eq_left (flatProp.apply_symm_apply τ).symm, pi_apply, pi_apply]
      dsimp only [propDist, qProp, flatProp]
      simp_rw [pi_apply]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [Finset.prod_comm]
      rfl
    · intro σ hne
      rw [ite_eq_right]
      intro h; exact hne (flatProp.injective (h.symm.trans (flatProp.apply_symm_apply τ).symm))
  let activeCount (σ : Fin n → Fin T → Fin n → Option Bool) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun ch : Fin n ↦ isActiveChain (σ v) ch = true).card
  let Good12 (σ : Fin n → Fin T → Fin n → Option Bool) : Prop :=
    (∀ v : Fin n, ((G.degree v : ℝ) * (activeCount σ v : ℝ)) ≤ C * (n : ℝ)) ∧
    (∀ w : Fin n, (∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ)) ≤ C * (n : ℝ))
  -- Event 1: outgoing active load bound `≤ η / 4`.
  have hBad1 :
      (propDist.toOuterMeasure
        {σ | ¬ ∀ v : Fin n, ((G.degree v : ℝ) * (activeCount σ v : ℝ)) ≤ C * (n : ℝ)}).toReal ≤
        η / 4 := by
    set badV : Fin n → Set (Fin n → Fin T → Fin n → Option Bool) := fun v ↦
      {σ | C * (n : ℝ) < (G.degree v : ℝ) * (activeCount σ v : ℝ)}
    have hsub :
        {σ | ¬ ∀ v : Fin n, ((G.degree v : ℝ) * (activeCount σ v : ℝ)) ≤ C * (n : ℝ)} ⊆
          ⋃ v ∈ (Finset.univ : Finset (Fin n)), badV v := by
      intro σ hσ
      push Not at hσ
      rcases hσ with ⟨v, hv⟩
      exact Set.mem_biUnion (Finset.mem_univ v) hv
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (propDist.toOuterMeasure.mono hsub)).trans ?_
    refine (toOuterMeasure_biUnion_finset_toReal_le propDist Finset.univ badV).trans ?_
    calc
      ∑ v : Fin n, (propDist.toOuterMeasure (badV v)).toReal
        ≤ ∑ _v : Fin n, Real.exp (-L) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          let scoreV : Fin n × Fin n → (Fin T → Option Bool) → ℝ := fun vc τ ↦
            if vc.1 = v ∧ ∃ t : Fin T, τ t = some true then 1 else 0
          have hscore_icc : ∀ vc τ, scoreV vc τ ∈ Set.Icc (0 : ℝ) 1 := fun vc τ ↦ by
            dsimp only [scoreV]; split_ifs <;> norm_num
          have hmean : ∑ vc : Fin n × Fin n, ∑ τ, (qProp vc τ).toReal * scoreV vc τ ≤
              (n : ℝ) * (T : ℝ) * lamMax := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
            · calc
                ∑ ch : Fin n, ∑ τ, (qProp (v, ch) τ).toReal * scoreV (v, ch) τ
                  = ∑ ch : Fin n, ∑ τ, (qProp (v, ch) τ).toReal *
                      (if ∃ t : Fin T, τ t = some true then (1 : ℝ) else 0) := by
                    refine Finset.sum_congr rfl fun ch _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
                    simp [scoreV]
                _ ≤ ∑ _ch : Fin n, (T : ℝ) * lamMax :=
                    Finset.sum_le_sum fun ch _ ↦ prob_isActiveChain_le hp hlam ch
                _ = (n : ℝ) * (T : ℝ) * lamMax := by simp [mul_assoc]
            · intro u _ hne
              refine Finset.sum_eq_zero fun ch _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
              simp [scoreV, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsubV : badV v ⊆ flatProp ⁻¹'
              {τ | 2 * ((n : ℝ) * (T : ℝ) * lamMax) + 3 * L ≤ ∑ vc, scoreV vc (τ vc)} := by
            intro σ hσ
            have hdeg_le_Δ : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by
              exact_mod_cast G.degree_le_maxDegree v
            have hdeg_le_n : (G.degree v : ℝ) ≤ (n : ℝ) := by
              have hle : G.degree v ≤ Fintype.card (Fin n) := by
                rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _
              have hR : (G.degree v : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := by exact_mod_cast hle
              simpa using hR
            have hsum_eq :
                (∑ vc : Fin n × Fin n, scoreV vc (flatProp σ vc)) = (activeCount σ v : ℝ) := by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
              · dsimp only [activeCount]
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun ch _ ↦ ?_
                simp [scoreV, flatProp, isActiveChain_eq_true_iff]
              · intro u _ hne
                refine Finset.sum_eq_zero fun ch _ ↦ ?_; simp [scoreV, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            change 2 * ((n : ℝ) * (T : ℝ) * lamMax) + 3 * L ≤
              ∑ vc : Fin n × Fin n, scoreV vc (flatProp σ vc)
            rw [hsum_eq]
            by_contra hlt
            push Not at hlt
            have hdeg_nonneg : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
            have h1 : (G.degree v : ℝ) * (activeCount σ v : ℝ) ≤
                (G.degree v : ℝ) * (2 * ((n : ℝ) * (T : ℝ) * lamMax) + 3 * L) :=
              mul_le_mul_of_nonneg_left hlt.le hdeg_nonneg
            have h2 : (G.degree v : ℝ) * (2 * ((n : ℝ) * (T : ℝ) * lamMax)) ≤
                4 * (T : ℝ) * (n : ℝ) := by
              have hda : (G.degree v : ℝ) * lamMax ≤ 2 :=
                (mul_le_mul_of_nonneg_right hdeg_le_Δ hlamMax0).trans hΔlam
              have hmul := mul_le_mul_of_nonneg_left hda (by positivity : 0 ≤ 2 * (n : ℝ) * (T : ℝ))
              linarith
            have h3 : (G.degree v : ℝ) * (3 * L) ≤ 3 * L * (n : ℝ) := by nlinarith
            have hlt' : C * (n : ℝ) < (G.degree v : ℝ) * (activeCount σ v : ℝ) := hσ
            dsimp only [C] at hlt'
            linarith
          have hprob := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (propDist.toOuterMeasure.mono hsubV)
          rw [← PMF.toOuterMeasure_map_apply, hflatProp] at hprob
          exact hprob.trans (chernoff_two_mul_add_three_log qProp scoreV hscore_icc
            (by positivity) hLnonneg hmean)
      _ = (n : ℝ) * (η / (4 * (n : ℝ) ^ 2)) := by simp [hexpL]
      _ ≤ η / 4 := by
          have h1 : (n : ℝ) * (η / (4 * (n : ℝ) ^ 2)) = η / (4 * (n : ℝ)) := by field_simp
          rw [h1]
          exact div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
  -- Event 2: incoming active load bound `≤ η / 4`.
  have hBad2 :
      (propDist.toOuterMeasure
        {σ | ¬ ∀ w : Fin n,
          (∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ)) ≤ C * (n : ℝ)}).toReal ≤
        η / 4 := by
    set badW : Fin n → Set (Fin n → Fin T → Fin n → Option Bool) := fun w ↦
      {σ | C * (n : ℝ) < ∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ)}
    have hsub :
        {σ | ¬ ∀ w : Fin n, (∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ)) ≤ C * (n : ℝ)} ⊆
          ⋃ w ∈ (Finset.univ : Finset (Fin n)), badW w := by
      intro σ hσ
      push Not at hσ
      rcases hσ with ⟨w, hw⟩
      exact Set.mem_biUnion (Finset.mem_univ w) hw
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (propDist.toOuterMeasure.mono hsub)).trans ?_
    refine (toOuterMeasure_biUnion_finset_toReal_le propDist Finset.univ badW).trans ?_
    calc
      ∑ w : Fin n, (propDist.toOuterMeasure (badW w)).toReal
        ≤ ∑ _w : Fin n, Real.exp (-L) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          let scoreW : Fin n × Fin n → (Fin T → Option Bool) → ℝ := fun vc τ ↦
            if vc.1 ∈ G.neighborFinset w ∧ ∃ t : Fin T, τ t = some true then 1 else 0
          have hscore_icc : ∀ vc τ, scoreW vc τ ∈ Set.Icc (0 : ℝ) 1 := fun vc τ ↦ by
            dsimp only [scoreW]; split_ifs <;> norm_num
          have hmean : ∑ vc : Fin n × Fin n, ∑ τ, (qProp vc τ).toReal * scoreW vc τ ≤
              2 * (T : ℝ) * (n : ℝ) := by
            rw [Fintype.sum_prod_type]
            have hdeg_le : ((G.neighborFinset w).card : ℝ) ≤ (G.maxDegree : ℝ) := by
              rw [G.card_neighborFinset_eq_degree]
              exact_mod_cast G.degree_le_maxDegree w
            calc
              ∑ u : Fin n, ∑ ch : Fin n, ∑ τ, (qProp (u, ch) τ).toReal * scoreW (u, ch) τ
                = ∑ u ∈ G.neighborFinset w, ∑ ch : Fin n, ∑ τ, (qProp (u, ch) τ).toReal *
                    (if ∃ t : Fin T, τ t = some true then (1 : ℝ) else 0) := by
                  have hsubSum :
                      ∑ u ∈ G.neighborFinset w, ∑ ch : Fin n, ∑ τ,
                          (qProp (u, ch) τ).toReal * scoreW (u, ch) τ =
                        ∑ u : Fin n, ∑ ch : Fin n, ∑ τ,
                          (qProp (u, ch) τ).toReal * scoreW (u, ch) τ :=
                    Finset.sum_subset (Finset.subset_univ (G.neighborFinset w)) fun u _ hnot ↦
                      Finset.sum_eq_zero fun ch _ ↦ Finset.sum_eq_zero fun τ _ ↦ by
                        rw [SimpleGraph.mem_neighborFinset] at hnot
                        simp [scoreW, hnot]
                  rw [← hsubSum]
                  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun ch _ ↦
                    Finset.sum_congr rfl fun τ _ ↦ by
                      rw [SimpleGraph.mem_neighborFinset] at hu
                      simp [scoreW, hu]
              _ ≤ ∑ _u ∈ G.neighborFinset w, ∑ _ch : Fin n, (T : ℝ) * lamMax :=
                  Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun ch _ ↦
                    prob_isActiveChain_le hp hlam ch
              _ = ((G.neighborFinset w).card : ℝ) * ((n : ℝ) * ((T : ℝ) * lamMax)) := by
                  simp
              _ ≤ 2 * (T : ℝ) * (n : ℝ) := by
                  have hda : ((G.neighborFinset w).card : ℝ) * lamMax ≤ 2 :=
                    (mul_le_mul_of_nonneg_right hdeg_le hlamMax0).trans hΔlam
                  have hmul := mul_le_mul_of_nonneg_left hda (by positivity : 0 ≤ (n : ℝ) * (T : ℝ))
                  linarith
          have hsubW : badW w ⊆ flatProp ⁻¹'
              {τ | 2 * (2 * (T : ℝ) * (n : ℝ)) + 3 * L ≤ ∑ vc, scoreW vc (τ vc)} := by
            intro σ hσ
            have hsum_eq :
                (∑ vc : Fin n × Fin n, scoreW vc (flatProp σ vc)) =
                  ∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ) := by
              rw [Fintype.sum_prod_type]
              have hsubSum :
                  ∑ u ∈ G.neighborFinset w, ∑ ch : Fin n, scoreW (u, ch) (flatProp σ (u, ch)) =
                    ∑ u : Fin n, ∑ ch : Fin n, scoreW (u, ch) (flatProp σ (u, ch)) :=
                Finset.sum_subset (Finset.subset_univ (G.neighborFinset w)) fun u _ hnot ↦
                  Finset.sum_eq_zero fun ch _ ↦ by
                    rw [SimpleGraph.mem_neighborFinset] at hnot
                    simp [scoreW, hnot]
              rw [← hsubSum]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              rw [SimpleGraph.mem_neighborFinset] at hu
              dsimp only [activeCount]
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun ch _ ↦ ?_
              simp [scoreW, flatProp, hu, isActiveChain_eq_true_iff]
            change 2 * (2 * (T : ℝ) * (n : ℝ)) + 3 * L ≤
              ∑ vc : Fin n × Fin n, scoreW vc (flatProp σ vc)
            rw [hsum_eq]
            have hlt' : C * (n : ℝ) < ∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ) := hσ
            dsimp only [C] at hlt'
            nlinarith
          have hprob := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (propDist.toOuterMeasure.mono hsubW)
          rw [← PMF.toOuterMeasure_map_apply, hflatProp] at hprob
          exact hprob.trans (chernoff_two_mul_add_three_log qProp scoreW hscore_icc
            (by positivity) hLnonneg hmean)
      _ = (n : ℝ) * (η / (4 * (n : ℝ) ^ 2)) := by simp [hexpL]
      _ ≤ η / 4 := by
          have h1 : (n : ℝ) * (η / (4 * (n : ℝ) ^ 2)) = η / (4 * (n : ℝ)) := by field_simp
          rw [h1]
          exact div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
  have hBad12 : (propDist.toOuterMeasure {σ | ¬ Good12 σ}).toReal ≤ η / 2 := by
    have hsub : {σ | ¬ Good12 σ} ⊆
        {σ | ¬ ∀ v : Fin n, ((G.degree v : ℝ) * (activeCount σ v : ℝ)) ≤ C * (n : ℝ)} ∪
        {σ | ¬ ∀ w : Fin n, (∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ)) ≤ C * (n : ℝ)} := by
      intro σ hσ
      rw [Set.mem_union]
      simp only [Set.mem_ofPred_eq, Good12] at hσ ⊢
      tauto
    have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (propDist.toOuterMeasure.mono hsub)
    have hu := MeasureTheory.measure_union_le (μ := propDist.toOuterMeasure)
      {σ | ¬ ∀ v : Fin n, ((G.degree v : ℝ) * (activeCount σ v : ℝ)) ≤ C * (n : ℝ)}
      {σ | ¬ ∀ w : Fin n, (∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ)) ≤ C * (n : ℝ)}
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hu
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at h2
    exact h1.trans (h2.trans (by linarith only [hBad1, hBad2]))
  let flatRel : (Fin n → Fin n → Fin n → Fin n) ≃ (Fin n × Fin n × Fin n → Fin n) :=
    { toFun := fun rel t ↦ rel t.1 t.2.1 t.2.2
      invFun := fun f u w ch ↦ f (u, w, ch)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let qRel : Fin n × Fin n × Fin n → PMF (Fin n) := fun _ ↦ uniformOfFintype (Fin n)
  have hflatRel : relDist.map flatRel = pi qRel := by
    ext f
    rw [PMF.map_apply, tsum_eq_single (flatRel.symm f)]
    · rw [ite_eq_left (flatRel.apply_symm_apply f).symm, pi_apply, pi_apply]
      dsimp only [relDist, qRel, flatRel]
      simp_rw [pi_apply]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [Fintype.prod_prod_type]
      rfl
    · intro rel hne
      rw [ite_eq_right]
      intro h; exact hne (flatRel.injective (h.symm.trans (flatRel.apply_symm_apply f).symm))
  -- Conditional on `Good12 σ`, Hop-1 and Hop-2 link overflows have combined prob `≤ η / 2`.
  have hCond : ∀ σ, Good12 σ →
      ((relDist.map (σ, ·)).toOuterMeasure {sr | ¬ GoodRouting G sr.1 sr.2 M_cap}).toReal ≤
        η / 2 := by
    intro σ hG12
    rw [PMF.toOuterMeasure_map_apply]
    have hMbound : 2 * C + 3 * L ≤ (M_cap : ℝ) := by dsimp only [C]; linarith
    -- Event 3: Hop-1 links `(v, r)`.
    have hE3 :
        (relDist.toOuterMeasure {rel | ¬ ∀ v r : Fin n,
          (Finset.univ.filter fun p : Fin n × Fin n ↦
            G.Adj v p.1 ∧ isActiveChain (σ v) p.2 = true ∧ rel v p.1 p.2 = r).card ≤
              M_cap}).toReal ≤ η / 4 := by
      set badVR : Fin n × Fin n → Set (Fin n → Fin n → Fin n → Fin n) := fun vr ↦
        {rel | M_cap < (Finset.univ.filter fun p : Fin n × Fin n ↦
          G.Adj vr.1 p.1 ∧ isActiveChain (σ vr.1) p.2 = true ∧ rel vr.1 p.1 p.2 = vr.2).card}
      have hsub :
          {rel | ¬ ∀ v r : Fin n,
            (Finset.univ.filter fun p : Fin n × Fin n ↦
              G.Adj v p.1 ∧ isActiveChain (σ v) p.2 = true ∧ rel v p.1 p.2 = r).card ≤ M_cap} ⊆
            ⋃ vr ∈ (Finset.univ : Finset (Fin n × Fin n)), badVR vr := by
        intro rel hrel
        push Not at hrel
        rcases hrel with ⟨v, r, hvr⟩
        exact Set.mem_biUnion (Finset.mem_univ (v, r)) hvr
      refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (relDist.toOuterMeasure.mono hsub)).trans ?_
      refine (toOuterMeasure_biUnion_finset_toReal_le relDist Finset.univ badVR).trans ?_
      calc
        ∑ vr : Fin n × Fin n, (relDist.toOuterMeasure (badVR vr)).toReal
          ≤ ∑ _vr : Fin n × Fin n, Real.exp (-L) := by
            refine Finset.sum_le_sum fun ⟨v, r⟩ _ ↦ ?_
            let sc : Fin n × Fin n × Fin n → Fin n → ℝ := fun t x ↦
              if t.1 = v ∧ G.Adj v t.2.1 ∧ isActiveChain (σ v) t.2.2 = true ∧ x = r then 1 else 0
            have hsc : ∀ t x, sc t x ∈ Set.Icc (0 : ℝ) 1 := fun t x ↦ by
              dsimp only [sc]; split_ifs <;> norm_num
            have hmean : ∑ t : Fin n × Fin n × Fin n, ∑ x, (qRel t x).toReal * sc t x ≤ C := by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
              · rw [Fintype.sum_prod_type]
                have hinner : ∀ w ch : Fin n,
                    (∑ x : Fin n, (qRel (v, w, ch) x).toReal * sc (v, w, ch) x) =
                      if G.Adj v w ∧ isActiveChain (σ v) ch = true then (n : ℝ)⁻¹ else 0 := by
                  intro w ch
                  by_cases hc : G.Adj v w ∧ isActiveChain (σ v) ch = true
                  · rw [ite_eq_left hc, Finset.sum_eq_single r]
                    · simp [sc, qRel, hc, uniformOfFintype_apply]
                    · intro x _ hx; simp [sc, hx]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · rw [ite_eq_right hc]
                    refine Finset.sum_eq_zero fun x _ ↦ ?_
                    have hsc0 : sc (v, w, ch) x = 0 := by
                      dsimp only [sc]
                      split_ifs with h
                      · exact absurd ⟨h.2.1, h.2.2.1⟩ hc
                      · rfl
                    rw [hsc0, mul_zero]
                simp_rw [hinner]
                have hsum_card :
                    (∑ w : Fin n, ∑ ch : Fin n,
                      if G.Adj v w ∧ isActiveChain (σ v) ch = true then (n : ℝ)⁻¹ else 0) =
                    ((G.degree v : ℝ) * (activeCount σ v : ℝ)) * (n : ℝ)⁻¹ := by
                  have h1 : ∀ w : Fin n,
                      (∑ ch : Fin n,
                        if G.Adj v w ∧ isActiveChain (σ v) ch = true then (n : ℝ)⁻¹ else 0) =
                      if G.Adj v w then (activeCount σ v : ℝ) * (n : ℝ)⁻¹ else 0 := by
                    intro w
                    by_cases hvw : G.Adj v w
                    · simp [hvw, activeCount, Finset.sum_ite]
                    · simp [hvw]
                  simp_rw [h1]
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
                  congr 2
                  have hfilt :
                      (Finset.univ.filter fun w : Fin n ↦ G.Adj v w) = G.neighborFinset v := by
                    ext w; simp [SimpleGraph.mem_neighborFinset]
                  rw [hfilt, G.card_neighborFinset_eq_degree]
                rw [hsum_card]
                calc
                  ((G.degree v : ℝ) * (activeCount σ v : ℝ)) * (n : ℝ)⁻¹
                    ≤ (C * (n : ℝ)) * (n : ℝ)⁻¹ :=
                      mul_le_mul_of_nonneg_right (hG12.1 v) (by positivity)
                  _ = C := by field_simp
              · intro u _ hne
                refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
                simp [sc, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hsubVR : badVR (v, r) ⊆ flatRel ⁻¹' {f | 2 * C + 3 * L ≤ ∑ t, sc t (f t)} := by
              intro rel hrel
              have hsum_eq :
                  (∑ t : Fin n × Fin n × Fin n, sc t (flatRel rel t)) =
                    ((Finset.univ.filter fun p : Fin n × Fin n ↦
                      G.Adj v p.1 ∧ isActiveChain (σ v) p.2 = true ∧
                        rel v p.1 p.2 = r).card : ℝ) := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
                · rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun p _ ↦ ?_
                  simp [sc, flatRel]
                · intro u _ hne
                  refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [sc, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              change 2 * C + 3 * L ≤ ∑ t : Fin n × Fin n × Fin n, sc t (flatRel rel t)
              rw [hsum_eq]
              have hgt : (M_cap : ℝ) < ((Finset.univ.filter fun p : Fin n × Fin n ↦
                G.Adj v p.1 ∧ isActiveChain (σ v) p.2 = true ∧ rel v p.1 p.2 = r).card : ℝ) := by
                exact_mod_cast hrel
              linarith
            have hprob := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              (relDist.toOuterMeasure.mono hsubVR)
            rw [← PMF.toOuterMeasure_map_apply, hflatRel] at hprob
            exact hprob.trans (chernoff_two_mul_add_three_log qRel sc hsc hCnonneg hLnonneg hmean)
        _ = (n : ℝ) ^ 2 * (η / (4 * (n : ℝ) ^ 2)) := by
            simp [hexpL, sq]
        _ = η / 4 := by field_simp
    -- Event 4: Hop-2 links `(r, w)`.
    have hE4 :
        (relDist.toOuterMeasure {rel | ¬ ∀ r w : Fin n,
          (Finset.univ.filter fun p : Fin n × Fin n ↦
            G.Adj p.1 w ∧ isActiveChain (σ p.1) p.2 = true ∧ rel p.1 w p.2 = r).card ≤
              M_cap}).toReal ≤ η / 4 := by
      set badRW : Fin n × Fin n → Set (Fin n → Fin n → Fin n → Fin n) := fun rwPair ↦
        {rel | M_cap < (Finset.univ.filter fun p : Fin n × Fin n ↦
          G.Adj p.1 rwPair.2 ∧ isActiveChain (σ p.1) p.2 = true ∧
            rel p.1 rwPair.2 p.2 = rwPair.1).card}
      have hsub :
          {rel | ¬ ∀ r w : Fin n,
            (Finset.univ.filter fun p : Fin n × Fin n ↦
              G.Adj p.1 w ∧ isActiveChain (σ p.1) p.2 = true ∧ rel p.1 w p.2 = r).card ≤ M_cap} ⊆
            ⋃ rwPair ∈ (Finset.univ : Finset (Fin n × Fin n)), badRW rwPair := by
        intro rel hrel
        push Not at hrel
        rcases hrel with ⟨r, w, hrw⟩
        exact Set.mem_biUnion (Finset.mem_univ (r, w)) hrw
      refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (relDist.toOuterMeasure.mono hsub)).trans ?_
      refine (toOuterMeasure_biUnion_finset_toReal_le relDist Finset.univ badRW).trans ?_
      calc
        ∑ rwPair : Fin n × Fin n, (relDist.toOuterMeasure (badRW rwPair)).toReal
          ≤ ∑ _rwPair : Fin n × Fin n, Real.exp (-L) := by
            refine Finset.sum_le_sum fun ⟨r, w⟩ _ ↦ ?_
            let sc : Fin n × Fin n × Fin n → Fin n → ℝ := fun t x ↦
              if t.2.1 = w ∧ G.Adj t.1 w ∧ isActiveChain (σ t.1) t.2.2 = true ∧ x = r then 1 else 0
            have hsc : ∀ t x, sc t x ∈ Set.Icc (0 : ℝ) 1 := fun t x ↦ by
              dsimp only [sc]; split_ifs <;> norm_num
            have hmean : ∑ t : Fin n × Fin n × Fin n, ∑ x, (qRel t x).toReal * sc t x ≤ C := by
              rw [Fintype.sum_prod_type]
              have hinner : ∀ u : Fin n,
                  (∑ wc : Fin n × Fin n, ∑ x : Fin n, (qRel (u, wc) x).toReal * sc (u, wc) x) =
                    if u ∈ G.neighborFinset w then (activeCount σ u : ℝ) * (n : ℝ)⁻¹ else 0 := by
                intro u
                rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
                · have hch : ∀ ch : Fin n,
                      (∑ x : Fin n, (qRel (u, w, ch) x).toReal * sc (u, w, ch) x) =
                        if G.Adj u w ∧ isActiveChain (σ u) ch = true then (n : ℝ)⁻¹ else 0 := by
                    intro ch
                    by_cases hc : G.Adj u w ∧ isActiveChain (σ u) ch = true
                    · rw [ite_eq_left hc, Finset.sum_eq_single r]
                      · simp [sc, qRel, hc, uniformOfFintype_apply]
                      · intro x _ hx; simp [sc, hx]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · rw [ite_eq_right hc]
                      refine Finset.sum_eq_zero fun x _ ↦ ?_
                      have hsc0 : sc (u, w, ch) x = 0 := by
                        dsimp only [sc]
                        split_ifs with h
                        · exact absurd ⟨h.2.1, h.2.2.1⟩ hc
                        · rfl
                      rw [hsc0, mul_zero]
                  simp_rw [hch]
                  by_cases huw : u ∈ G.neighborFinset w
                  · have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G w u).mp huw |>.symm
                    simp [huw, hadj, activeCount, Finset.sum_ite]
                  · have hnot : ¬ G.Adj u w := fun h ↦
                      huw ((SimpleGraph.mem_neighborFinset G w u).mpr h.symm)
                    simp [huw, hnot]
                · intro w' _ hne
                  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
                  simp [sc, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [hinner, ← Finset.sum_filter]
              have hfilt : (Finset.univ.filter fun u : Fin n ↦ u ∈ G.neighborFinset w) =
                  G.neighborFinset w := by ext u; simp
              rw [hfilt, ← Finset.sum_mul]
              calc
                (∑ u ∈ G.neighborFinset w, (activeCount σ u : ℝ)) * (n : ℝ)⁻¹
                  ≤ (C * (n : ℝ)) * (n : ℝ)⁻¹ :=
                    mul_le_mul_of_nonneg_right (hG12.2 w) (by positivity)
                _ = C := by field_simp
            have hsubRW : badRW (r, w) ⊆ flatRel ⁻¹' {f | 2 * C + 3 * L ≤ ∑ t, sc t (f t)} := by
              intro rel hrel
              have hsum_eq :
                  (∑ t : Fin n × Fin n × Fin n, sc t (flatRel rel t)) =
                    ((Finset.univ.filter fun p : Fin n × Fin n ↦
                      G.Adj p.1 w ∧ isActiveChain (σ p.1) p.2 = true ∧
                        rel p.1 w p.2 = r).card : ℝ) := by
                rw [Fintype.sum_prod_type]
                have hinner : ∀ u : Fin n,
                    (∑ wc : Fin n × Fin n, sc (u, wc) (flatRel rel (u, wc))) =
                      ∑ ch : Fin n,
                        if G.Adj u w ∧ isActiveChain (σ u) ch = true ∧ rel u w ch = r then (1 : ℝ)
                        else 0 := by
                  intro u
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
                  · refine Finset.sum_congr rfl fun ch _ ↦ ?_; simp [sc, flatRel]
                  · intro w' _ hne
                    refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [sc, hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hinner]
                rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
                simp
              change 2 * C + 3 * L ≤ ∑ t : Fin n × Fin n × Fin n, sc t (flatRel rel t)
              rw [hsum_eq]
              have hgt : (M_cap : ℝ) < ((Finset.univ.filter fun p : Fin n × Fin n ↦
                G.Adj p.1 w ∧ isActiveChain (σ p.1) p.2 = true ∧ rel p.1 w p.2 = r).card : ℝ) := by
                exact_mod_cast hrel
              linarith
            have hprob := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              (relDist.toOuterMeasure.mono hsubRW)
            rw [← PMF.toOuterMeasure_map_apply, hflatRel] at hprob
            exact hprob.trans (chernoff_two_mul_add_three_log qRel sc hsc hCnonneg hLnonneg hmean)
        _ = (n : ℝ) ^ 2 * (η / (4 * (n : ℝ) ^ 2)) := by simp [hexpL, sq]
        _ = η / 4 := by field_simp
    have hsub34 :
        ((Prod.mk σ) ⁻¹' {sr | ¬ GoodRouting G sr.1 sr.2 M_cap}) ⊆
          {rel | ¬ ∀ v r : Fin n,
            (Finset.univ.filter fun p : Fin n × Fin n ↦
              G.Adj v p.1 ∧ isActiveChain (σ v) p.2 = true ∧ rel v p.1 p.2 = r).card ≤ M_cap} ∪
          {rel | ¬ ∀ r w : Fin n,
            (Finset.univ.filter fun p : Fin n × Fin n ↦
              G.Adj p.1 w ∧ isActiveChain (σ p.1) p.2 = true ∧
                rel p.1 w p.2 = r).card ≤ M_cap} := by
      intro rel hrel
      rw [Set.mem_union]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, goodRouting_iff] at hrel ⊢
      tauto
    have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (relDist.toOuterMeasure.mono hsub34)
    have hu := MeasureTheory.measure_union_le (μ := relDist.toOuterMeasure)
      {rel | ¬ ∀ v r : Fin n,
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          G.Adj v p.1 ∧ isActiveChain (σ v) p.2 = true ∧ rel v p.1 p.2 = r).card ≤ M_cap}
      {rel | ¬ ∀ r w : Fin n,
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          G.Adj p.1 w ∧ isActiveChain (σ p.1) p.2 = true ∧ rel p.1 w p.2 = r).card ≤ M_cap}
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hu
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at h2
    exact h1.trans (h2.trans (by linarith only [hE3, hE4]))
  have hcomb := toOuterMeasure_toReal_bind_of_le propDist (fun σ ↦ relDist.map (σ, ·))
    {sr | ¬ GoodRouting G sr.1 sr.2 M_cap} {σ | Good12 σ} (by linarith) hCond
  have hcompl : ({σ | Good12 σ}ᶜ : Set _) = {σ | ¬ Good12 σ} := rfl
  rw [hcompl] at hcomb
  linarith

/-- General multi-fugacity exactness & routing-failure bound for `hardcoreFastBatchProt`:
whenever `Δ ≥ 2`, `lamVec ch ≤ α / (Δ - 1)` (`0 ≤ α < 1`), and
`M_cap ≥ 8 · T + 9 · log(4 · n² / η)`, the protocol's output distribution is within total variation
distance `η` of the exact product of `T`-step hardcore Distributed Metropolis-Hastings chains. -/
theorem hardcoreFastBatchProt_dist_le {n T M_cap : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) {α η : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hη : 0 < η) (hη1 : η ≤ 1)
    {lamVec : Fin n → ℝ≥0} {p : ℝ≥0} (hp : p ≤ 1)
    (hlam : ∀ ch, (lamVec ch : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1))
    (hM : 8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η) ≤ (M_cap : ℝ)) :
    dist ((hardcoreFastBatchProt hn T M_cap lamVec p).runPMF (fun v w ↦ decide (G.Adj v w)))
      ((pi fun ch : Fin n ↦ ((hardcoreMH G (lamVec ch) p) ^ T) (fun _ ↦ false)).map
        (fun X v ch ↦ X ch v)) ≤ η := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let propDist : PMF (Fin n → Fin T → Fin n → Option Bool) :=
    pi fun _ : Fin n ↦ pi fun _ : Fin T ↦ pi fun ch : Fin n ↦ hcPropPMF (lamVec ch) p
  let relDist : PMF (Fin n → Fin n → Fin n → Fin n) :=
    pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ uniformOfFintype (Fin n)
  let joint : PMF ((Fin n → Fin T → Fin n → Option Bool) × (Fin n → Fin n → Fin n → Fin n)) :=
    propDist.bind fun σ ↦ relDist.map (σ, ·)
  have hrun_eq := hardcoreFastBatchProt_runPMF_eq_joint hn T M_cap lamVec p G
  let fExact : (Fin n → Fin T → Fin n → Option Bool) × (Fin n → Fin n → Fin n → Fin n) →
      (Fin n → Fin n → Bool) := fun sr v ch ↦
    hardcoreDetSteps G (fun _ ↦ false) T (fun t u ↦ sr.1 u t ch) v
  have hexact_eq :
      (pi fun ch : Fin n ↦ ((hardcoreMH G (lamVec ch) p) ^ T) (fun _ ↦ false)).map
        (fun X v ch ↦ X ch v) = joint.map fExact := by
    have hfst : joint.map Prod.fst = propDist := by
      dsimp only [joint]
      rw [PMF.map_bind]
      have hconst : ∀ σ : Fin n → Fin T → Fin n → Option Bool,
          (relDist.map (σ, ·)).map Prod.fst = PMF.pure σ := fun σ ↦ by
        rw [PMF.map_comp]
        exact PMF.map_const relDist σ
      simp_rw [hconst, PMF.bind_pure]
    have hcomp : joint.map fExact =
        propDist.map (fun σ v ch ↦
          hardcoreDetSteps G (fun _ ↦ false) T (fun t u ↦ σ u t ch) v) := by
      rw [← hfst, PMF.map_comp]; rfl
    rw [hcomp]
    let transp : (Fin n → Fin T → Fin n → Option Bool) ≃ (Fin n → Fin T → Fin n → Option Bool) :=
      { toFun := fun σ ch t u ↦ σ u t ch
        invFun := fun τ u t ch ↦ τ ch t u
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have htransp :
        propDist.map transp =
          pi fun ch : Fin n ↦ pi fun _ : Fin T ↦ pi fun _ : Fin n ↦ hcPropPMF (lamVec ch) p := by
      ext τ
      rw [PMF.map_apply, tsum_eq_single (transp.symm τ)]
      · rw [ite_eq_left (transp.apply_symm_apply τ).symm, pi_apply, pi_apply]
        dsimp only [propDist, transp]
        simp_rw [pi_apply]
        calc
          ∏ u : Fin n, ∏ t : Fin T, ∏ ch : Fin n, hcPropPMF (lamVec ch) p (τ ch t u)
            = ∏ t : Fin T, ∏ u : Fin n, ∏ ch : Fin n, hcPropPMF (lamVec ch) p (τ ch t u) :=
              Finset.prod_comm
          _ = ∏ t : Fin T, ∏ ch : Fin n, ∏ u : Fin n, hcPropPMF (lamVec ch) p (τ ch t u) :=
              Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm
          _ = ∏ ch : Fin n, ∏ t : Fin T, ∏ u : Fin n, hcPropPMF (lamVec ch) p (τ ch t u) :=
              Finset.prod_comm
      · intro σ hne
        rw [ite_eq_right]
        intro h; exact hne (transp.injective (h.symm.trans (transp.apply_symm_apply τ).symm))
    have hfactor :
        propDist.map (fun σ v ch ↦ hardcoreDetSteps G (fun _ ↦ false) T (fun t u ↦ σ u t ch) v) =
        ((propDist.map transp).map (fun τ ch ↦ hardcoreDetSteps G (fun _ ↦ false) T (τ ch))).map
          (fun X v ch ↦ X ch v) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hfactor, htransp, ← Cslib.Probability.PMF.pi_map]
    congr 1
    refine congrArg pi (funext fun ch ↦ ?_)
    exact hardcoreMH_pow_eq_map_detSteps G (lamVec ch) hp (fun _ ↦ false) T
  rw [hrun_eq, hexact_eq]
  refine (dist_map_le_prob_ne joint (hardcoreFastBatchEval T M_cap G) fExact).trans ?_
  have hsub : {sr | hardcoreFastBatchEval T M_cap G sr ≠ fExact sr} ⊆
      {sr | ¬ GoodRouting G sr.1 sr.2 M_cap} := by
    intro ⟨σ, rel⟩ hne hGood
    exact hne (hardcoreFastBatchEval_exact_on_goodRouting G σ rel hGood)
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (joint.toOuterMeasure.mono hsub)).trans
    (prob_not_goodRouting_le hn G hΔ hα0 hα1 hη hη1 hp hlam hM)

end Concentration

/-! ### Hardcore Fast `n`-Sampling Theorem (Section 3.2, line 263) -/

section HardcoreNSampling

/-- **Hardcore Fast `n`-Sampling Theorem (Section 3.2, line 263)**:
Fix `n ≥ 1`, `0 ≤ α < 1`, target per-chain TV accuracy `δ > 0`, and fugacity `lam : ℝ≥0`.
There exists a randomized Congested Clique protocol `P` over the `O(log n)`-bit message alphabet
`HardcoreFastMsg n` running in `1 ≤ P.rounds ≤ Õ(1)` (`Θ̃(1)`) rounds such that, on every graph
`G` on `Fin n` with maximum degree `Δ ≥ 2` and `lam ≤ α / (Δ - 1)`:
1. `P` couples with `n` exact `T`-step Distributed Metropolis-Hastings chains with failure
   probability at most `1 / n²` (total variation distance `≤ 1 / n²`); and
2. `P`'s output distribution is within total variation distance `1 / n² + n · δ` of `n` i.i.d.
   samples from the hardcore Gibbs distribution `(hardcoreMRF G lam).pmf`. -/
theorem hardcoreFastNSampling {n : ℕ} (hn : 1 ≤ n) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ : 0 < δ) (lam : ℝ≥0) :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool)
      (HardcoreFastMsg n) (fun _ ↦ Fin n → Bool),
      1 ≤ P.rounds ∧
      (P.rounds : ℝ) ≤
        (let p := hardcoreActivationProb α
         let T := max 1 ⌈(Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2⌉₊
         (T : ℝ) * (16 * (T : ℝ) + 18 * Real.log (4 * (n : ℝ) ^ 4) + 2)) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        2 ≤ G.maxDegree →
        (lam : ℝ) ≤ α / ((G.maxDegree : ℝ) - 1) →
        let p := hardcoreActivationProb α
        let T := max 1 ⌈(Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2⌉₊
        dist (P.runPMF (fun v w ↦ decide (G.Adj v w)))
          ((pi fun _ : Fin n ↦ ((hardcoreMH G lam p) ^ T) (fun _ ↦ false)).map
            (fun X v ch ↦ X ch v)) ≤ 1 / (n : ℝ) ^ 2 ∧
        dist (P.runPMF (fun v w ↦ decide (G.Adj v w)))
          ((pi fun _ : Fin n ↦
            (hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)).map
              (fun X v ch ↦ X ch v)) ≤ 1 / (n : ℝ) ^ 2 + (n : ℝ) * δ := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set p := hardcoreActivationProb α
  have hp1 : p ≤ 1 := hardcoreActivationProb_le_one hα0 hα1
  set T : ℕ := max 1 ⌈(Real.log (n : ℝ) - Real.log δ) / (p : ℝ) ^ 2⌉₊
  set η : ℝ := 1 / (n : ℝ) ^ 2
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one (sq_pos_of_pos hnPos)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have harg : 4 * (n : ℝ) ^ 2 / η = 4 * (n : ℝ) ^ 4 := by
    dsimp only [η]; field_simp
  set M_cap : ℕ := ⌈8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 4)⌉₊
  have hlog_pos : 0 < Real.log (4 * (n : ℝ) ^ 4) := by
    refine Real.log_pos ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    linarith
  have hT1 : 1 ≤ T := le_max_left _ _
  have hM1 : 1 ≤ M_cap := by
    dsimp only [M_cap]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  refine ⟨hardcoreFastBatchProt hn T M_cap (fun _ ↦ lam) p, ?_, ?_, fun G _ hΔ hlam ↦ ?_⟩
  · rw [hardcoreFastBatchProt_rounds]
    nlinarith
  · rw [hardcoreFastBatchProt_rounds]
    change ((T * (2 * M_cap) : ℕ) : ℝ) ≤
      (T : ℝ) * (16 * (T : ℝ) + 18 * Real.log (4 * (n : ℝ) ^ 4) + 2)
    push_cast
    have hMle : (M_cap : ℝ) ≤ 8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 4) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmul := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
    linarith
  · have hMge : 8 * (T : ℝ) + 9 * Real.log (4 * (n : ℝ) ^ 2 / η) ≤ (M_cap : ℝ) := by
      rw [harg]; exact Nat.le_ceil _
    have hdist1 :
        dist ((hardcoreFastBatchProt hn T M_cap (fun _ ↦ lam) p).runPMF
            (fun v w ↦ decide (G.Adj v w)))
          ((pi fun _ : Fin n ↦ ((hardcoreMH G lam p) ^ T) (fun _ ↦ false)).map
            (fun X v ch ↦ X ch v)) ≤ η :=
      hardcoreFastBatchProt_dist_le hn G hΔ hα0 hα1 hη hη1 hp1 (fun _ ↦ hlam) hMge
    refine ⟨hdist1, ?_⟩
    have hmix_each :
        dist (((hardcoreMH G lam p) ^ T) (fun _ ↦ false))
          ((hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)) ≤ δ := by
      refine hardcoreMixing G hΔ hα0 hα1 hlam hδ (false_mem_indepLabelings G) ?_
      simpa only [Fintype.card_fin] using (le_max_right 1 _ : _ ≤ T)
    have hdist2 :
        dist ((pi fun _ : Fin n ↦ ((hardcoreMH G lam p) ^ T) (fun _ ↦ false)).map
            (fun X v ch ↦ X ch v))
          ((pi fun _ : Fin n ↦
            (hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)).map
              (fun X v ch ↦ X ch v)) ≤ (n : ℝ) * δ := by
      calc
        dist ((pi fun _ : Fin n ↦ ((hardcoreMH G lam p) ^ T) (fun _ ↦ false)).map
            (fun X v ch ↦ X ch v))
          ((pi fun _ : Fin n ↦
            (hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)).map
              (fun X v ch ↦ X ch v))
          ≤ dist (pi fun _ : Fin n ↦ ((hardcoreMH G lam p) ^ T) (fun _ ↦ false))
              (pi fun _ : Fin n ↦
                (hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)) :=
            dist_map_le _ _ _
        _ ≤ ∑ _ch : Fin n,
              dist (((hardcoreMH G lam p) ^ T) (fun _ ↦ false))
                ((hardcoreMRF G lam).pmf (hardcoreMRF_partitionFunction_pos G lam)) :=
            dist_pi_le_sum _ _
        _ ≤ ∑ _ch : Fin n, δ := Finset.sum_le_sum fun _ _ ↦ hmix_each
        _ = (n : ℝ) * δ := by simp
    exact (dist_triangle _ _ _).trans (add_le_add hdist1 hdist2)

end HardcoreNSampling

end Papers.arxiv_2508_13083
