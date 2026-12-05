module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.HitTimeLaplace

import TauCeti.Probability.Independence.InfinitePi

/-!
# Distributional Transfer Between Arbitrary and Canonical Birth-and-Death CTRWs

Establishes equivalence in distribution between any abstract realization satisfying
`IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus` and the canonical product space
`(CanonicalCtrwSpace, canonicalCtrwMeasure ν₀ p μPlus μMinus)`:

1. **Canonical instantiation (non-vacuity)**: `canonicalCtrw_isBirthDeathCTRW` proves that
   `(canonicalChain, canonicalTauPlus, canonicalTauMinus)` under `canonicalCtrwMeasure` satisfies
   `IsBirthDeathCTRW`.
2. **Canonical embedding and joint law pushforward**: `toCanonicalCtrwSpace`,
   `IsBirthDeathCTRW.aemeasurable_toCanonical`, and `IsBirthDeathCTRW.map_eq_canonicalCtrwMeasure`
   show that pushing forward `P` along the coordinate embedding yields `canonicalCtrwMeasure`.
3. **Transfer of path regularity, hitting times, and explosion**: `IsBirthDeathCTRW.ae_tau_pos`,
   `IsBirthDeathCTRW.ae_pos_and_nearestNeighbor`, `IsBirthDeathCTRW.map_ctrwHitTime`,
   `IsBirthDeathCTRW.map_ctrwExplosionTime`, and event probability equalities
   (`prob_ctrwHitTime_gt`, `probReal_ctrwHitTime_gt`, `prob_ctrwExplosionTime_lt_top`,
   `prob_ctrwExplosionTime_eq_top`).

## Main declarations

* `canonicalCtrw_isBirthDeathCTRW`
* `toCanonicalCtrwSpace`, `IsBirthDeathCTRW.aemeasurable_toCanonical`,
  `IsBirthDeathCTRW.map_eq_canonicalCtrwMeasure`, `IsBirthDeathCTRW.hasLaw_toCanonical`
* `ctrwHitTime_eq_canonicalCtrwHitTime_comp`, `ctrwExplosionTime_eq_canonicalCtrwExplosionTime_comp`
* `IsBirthDeathCTRW.ae_pos_and_nearestNeighbor`, `IsBirthDeathCTRW.aemeasurable_ctrwHitTime`,
  `IsBirthDeathCTRW.aemeasurable_ctrwExplosionTime`, `IsBirthDeathCTRW.map_ctrwHitTime`,
  `IsBirthDeathCTRW.map_ctrwExplosionTime`, `IsBirthDeathCTRW.prob_ctrwHitTime_gt`,
  `IsBirthDeathCTRW.probReal_ctrwHitTime_gt`, `IsBirthDeathCTRW.probReal_ctrwHitTime_zero_gt`,
  `IsBirthDeathCTRW.prob_ctrwExplosionTime_lt_top`, `IsBirthDeathCTRW.prob_ctrwExplosionTime_eq_top`

## Source correspondence

Supports the distributional invariance statements in Sections 2 and 3 of Pilipenko and Tkachenko
(`arXiv:2511.11076`), ensuring all theorems stated for an arbitrary realization `(X, τPlus, τMinus)`
satisfying `IsBirthDeathCTRW` transfer directly from `canonicalCtrwMeasure`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Canonical Instantiation of `IsBirthDeathCTRW` -/

private def waitingSumEquiv :
    ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) ≃ᵐ (((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)) where
  toFun w := (fun ik ↦ w (Sum.inl ik), fun ik ↦ w (Sum.inr ik))
  invFun uv := Sum.elim uv.1 uv.2
  left_inv w := by ext idx; cases idx <;> rfl
  right_inv uv := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun
    | Sum.inl ik => (measurable_pi_apply ik).comp measurable_fst
    | Sum.inr ik => (measurable_pi_apply ik).comp measurable_snd

private lemma infinitePi_map_waitingSumEquiv (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] :
    (Measure.infinitePi
        (Sum.elim (fun ik : ℕ × ℕ ↦ μPlus ik.1) (fun ik : ℕ × ℕ ↦ μMinus ik.1))).map
        waitingSumEquiv =
      (Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1).prod
        (Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1) := by
  have : ∀ idx : (ℕ × ℕ) ⊕ (ℕ × ℕ),
      IsProbabilityMeasure
        (Sum.elim (fun ik : ℕ × ℕ ↦ μPlus ik.1) (fun ik : ℕ × ℕ ↦ μMinus ik.1) idx) := by
    rintro (ik | ik) <;> dsimp <;> infer_instance
  have hdisj : Disjoint (Set.range (Sum.inl : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)))
      (Set.range Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    cases h
  let μSum : (ℕ × ℕ) ⊕ (ℕ × ℕ) → Measure ℝ :=
    Sum.elim (fun ik : ℕ × ℕ ↦ μPlus ik.1) (fun ik : ℕ × ℕ ↦ μMinus ik.1)
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp μSum
    (e := (Sum.inl : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)))
    (g := (Sum.inr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)))
    Sum.inr_injective hdisj
  have hleft := Measure.map_infinitePi_infinitePi_of_inj (P := μSum) Sum.inl_injective
  rw [hleft] at hpair
  rw [show (⇑waitingSumEquiv : ((ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) → (((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ))) =
      fun x ↦ (fun a ↦ x (Sum.inl a), fun b ↦ x (Sum.inr b)) from rfl]
  simpa only [μSum, Sum.elim_inl, Sum.elim_inr] using hpair

private lemma infinitePi_prod_map_waitingSumEquiv_symm (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] :
    ((Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1).prod
        (Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1)).map waitingSumEquiv.symm =
      Measure.infinitePi
        (Sum.elim (fun ik : ℕ × ℕ ↦ μPlus ik.1) (fun ik : ℕ × ℕ ↦ μMinus ik.1)) :=
  ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq waitingSumEquiv).mp
    (infinitePi_map_waitingSumEquiv μPlus μMinus)).symm

/-- The canonical coordinate processes on `(CanonicalCtrwSpace, canonicalCtrwMeasure)` satisfy
`IsBirthDeathCTRW`, establishing non-vacuity of the specification. -/
theorem canonicalCtrw_isBirthDeathCTRW (ν₀ : Measure ℕ) [IsProbabilityMeasure ν₀]
    (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] :
    IsBirthDeathCTRW (canonicalCtrwMeasure ν₀ p μPlus μMinus) ν₀ p μPlus μMinus
      canonicalChain canonicalTauPlus canonicalTauMinus := by
  let P := canonicalCtrwMeasure ν₀ p μPlus μMinus
  let M := markovChainLaw ν₀ (birthDeathKernel p)
  let PPlus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1
  let PMinus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1
  have hP_def : P = M.prod (PPlus.prod PMinus) := canonicalCtrwMeasure_def ν₀ p μPlus μMinus
  have htauPlus : ∀ i k : ℕ, HasLaw (canonicalTauPlus i k) (μPlus i) P := fun i k ↦ by
    have hfn : canonicalTauPlus i k =
        (fun u : (ℕ × ℕ) → ℝ ↦ u (i, k)) ∘ Prod.fst ∘ Prod.snd :=
      funext (canonicalTauPlus_def i k)
    change HasLaw (canonicalTauPlus i k) (μPlus i) (M.prod (PPlus.prod PMinus))
    rw [hfn]
    exact ((measurePreserving_eval_infinitePi (fun ik : ℕ × ℕ ↦ μPlus ik.1) (i, k)).comp
      (measurePreserving_fst.comp measurePreserving_snd)).hasLaw
  have htauMinus : ∀ i k : ℕ, HasLaw (canonicalTauMinus i k) (μMinus i) P := fun i k ↦ by
    have hfn : canonicalTauMinus i k =
        (fun v : (ℕ × ℕ) → ℝ ↦ v (i, k)) ∘ Prod.snd ∘ Prod.snd :=
      funext (canonicalTauMinus_def i k)
    change HasLaw (canonicalTauMinus i k) (μMinus i) (M.prod (PPlus.prod PMinus))
    rw [hfn]
    exact ((measurePreserving_eval_infinitePi (fun ik : ℕ × ℕ ↦ μMinus ik.1) (i, k)).comp
      (measurePreserving_snd.comp measurePreserving_snd)).hasLaw
  refine ⟨inferInstance, ?_, htauPlus, htauMinus, ?_, ?_⟩
  · have hfn : (fun (ω : CanonicalCtrwSpace) n ↦ canonicalChain n ω) = Prod.fst := by
      ext ω n; rfl
    change HasLaw (fun (ω : CanonicalCtrwSpace) n ↦ canonicalChain n ω) M
      (M.prod (PPlus.prod PMinus))
    rw [hfn]
    exact measurePreserving_fst.hasLaw
  · have h1 : (fun (ω : CanonicalCtrwSpace) n ↦ canonicalChain n ω) = fun ω ↦ id ω.1 := by
      ext ω n; rfl
    have h2 : (fun ω : CanonicalCtrwSpace ↦
        (fun ik : ℕ × ℕ ↦ canonicalTauPlus ik.1 ik.2 ω,
         fun ik : ℕ × ℕ ↦ canonicalTauMinus ik.1 ik.2 ω)) = fun ω ↦ id ω.2 := by
      ext ω ik <;> rfl
    change IndepFun _ _ (M.prod (PPlus.prod PMinus))
    rw [h1, h2]
    exact indepFun_prod measurable_id measurable_id
  · let f : (ℕ × ℕ) ⊕ (ℕ × ℕ) → CanonicalCtrwSpace → ℝ := fun idx ↦
      match idx with
      | Sum.inl (i, k) => canonicalTauPlus i k
      | Sum.inr (i, k) => canonicalTauMinus i k
    have hf_meas : ∀ idx, Measurable (f idx) := by
      rintro (⟨i, k⟩ | ⟨i, k⟩)
      · exact (measurable_pi_apply (i, k)).comp (measurable_fst.comp measurable_snd)
      · exact (measurable_pi_apply (i, k)).comp (measurable_snd.comp measurable_snd)
    change iIndepFun f P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hf_meas]
    have hcomp : (fun ω idx ↦ f idx ω) = ⇑waitingSumEquiv.symm ∘ Prod.snd := by
      ext ω (⟨i, k⟩ | ⟨i, k⟩) <;> rfl
    have hmap_coord : (fun idx ↦ P.map (f idx)) =
        Sum.elim (fun ik : ℕ × ℕ ↦ μPlus ik.1) (fun ik : ℕ × ℕ ↦ μMinus ik.1) := by
      ext idx s hs
      cases idx with
      | inl ik => rw [(htauPlus ik.1 ik.2).map_eq]; rfl
      | inr ik => rw [(htauMinus ik.1 ik.2).map_eq]; rfl
    rw [hcomp, ← Measure.map_map waitingSumEquiv.symm.measurable measurable_snd,
      show P.map Prod.snd = PPlus.prod PMinus from by
        rw [hP_def, Measure.map_snd_prod, measure_univ, one_smul],
      infinitePi_prod_map_waitingSumEquiv_symm, hmap_coord]

/-! ### 2. Canonical Embedding and Joint Law Pushforward -/

/-- Canonical embedding of a birth-and-death CTRW realization `(X, τPlus, τMinus)` on `Ω` into
`CanonicalCtrwSpace`. -/
def toCanonicalCtrwSpace {Ω : Type*} (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)
    (ω : Ω) : CanonicalCtrwSpace :=
  (fun n ↦ X n ω, fun ik ↦ τPlus ik.1 ik.2 ω, fun ik ↦ τMinus ik.1 ik.2 ω)

/-- Definitional expansion of `toCanonicalCtrwSpace`. -/
lemma toCanonicalCtrwSpace_def {Ω : Type*} (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)
    (ω : Ω) :
    toCanonicalCtrwSpace X τPlus τMinus ω =
      (fun n ↦ X n ω, fun ik ↦ τPlus ik.1 ik.2 ω, fun ik ↦ τMinus ik.1 ik.2 ω) := (rfl)

/-- Evaluating `canonicalChain k` on `toCanonicalCtrwSpace` recovers `X k`. -/
@[simp]
lemma canonicalChain_toCanonicalCtrwSpace {Ω : Type*} (X : ℕ → Ω → ℕ)
    (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    canonicalChain k (toCanonicalCtrwSpace X τPlus τMinus ω) = X k ω := (rfl)

/-- Evaluating `canonicalTauPlus i k` on `toCanonicalCtrwSpace` recovers `τPlus i k`. -/
@[simp]
lemma canonicalTauPlus_toCanonicalCtrwSpace {Ω : Type*} (X : ℕ → Ω → ℕ)
    (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (i k : ℕ) (ω : Ω) :
    canonicalTauPlus i k (toCanonicalCtrwSpace X τPlus τMinus ω) = τPlus i k ω := (rfl)

/-- Evaluating `canonicalTauMinus i k` on `toCanonicalCtrwSpace` recovers `τMinus i k`. -/
@[simp]
lemma canonicalTauMinus_toCanonicalCtrwSpace {Ω : Type*} (X : ℕ → Ω → ℕ)
    (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (i k : ℕ) (ω : Ω) :
    canonicalTauMinus i k (toCanonicalCtrwSpace X τPlus τMinus ω) = τMinus i k ω := (rfl)

/-- The canonical embedding `toCanonicalCtrwSpace X τPlus τMinus` is `AEMeasurable` under `P`. -/
lemma IsBirthDeathCTRW.aemeasurable_toCanonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus) :
    AEMeasurable (toCanonicalCtrwSpace X τPlus τMinus) P := by
  have hplus : AEMeasurable (fun ω (ik : ℕ × ℕ) ↦ τPlus ik.1 ik.2 ω) P :=
    aemeasurable_pi_iff.mpr fun ik ↦ (h.tauPlus_hasLaw ik.1 ik.2).aemeasurable
  have hminus : AEMeasurable (fun ω (ik : ℕ × ℕ) ↦ τMinus ik.1 ik.2 ω) P :=
    aemeasurable_pi_iff.mpr fun ik ↦ (h.tauMinus_hasLaw ik.1 ik.2).aemeasurable
  rw [show toCanonicalCtrwSpace X τPlus τMinus =
      fun ω ↦ (fun n ↦ X n ω, fun ik ↦ τPlus ik.1 ik.2 ω, fun ik ↦ τMinus ik.1 ik.2 ω) from
      funext (toCanonicalCtrwSpace_def X τPlus τMinus)]
  exact h.chain_hasLaw.aemeasurable.prodMk (hplus.prodMk hminus)

/-- The pushforward of `P` under `toCanonicalCtrwSpace` equals `canonicalCtrwMeasure`. -/
theorem IsBirthDeathCTRW.map_eq_canonicalCtrwMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus) :
    P.map (toCanonicalCtrwSpace X τPlus τMinus) = canonicalCtrwMeasure ν₀ p μPlus μMinus := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : ∀ i, IsProbabilityMeasure (μPlus i) := fun i ↦ by
    rw [← (h.tauPlus_hasLaw i 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (h.tauPlus_hasLaw i 0).aemeasurable).mpr
      h.isProbabilityMeasure
  have : ∀ i, IsProbabilityMeasure (μMinus i) := fun i ↦ by
    rw [← (h.tauMinus_hasLaw i 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (h.tauMinus_hasLaw i 0).aemeasurable).mpr
      h.isProbabilityMeasure
  let W : Ω → ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ) := fun ω ↦
    (fun ik ↦ τPlus ik.1 ik.2 ω, fun ik ↦ τMinus ik.1 ik.2 ω)
  have hW_ae : AEMeasurable W P :=
    (aemeasurable_pi_iff.mpr fun ik : ℕ × ℕ ↦ (h.tauPlus_hasLaw ik.1 ik.2).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun ik : ℕ × ℕ ↦ (h.tauMinus_hasLaw ik.1 ik.2).aemeasurable)
  let Z : (ℕ × ℕ) ⊕ (ℕ × ℕ) → Ω → ℝ := fun idx ↦
    match idx with
    | Sum.inl (i, k) => τPlus i k
    | Sum.inr (i, k) => τMinus i k
  have hZ_ae : ∀ idx, AEMeasurable (Z idx) P := by
    rintro (⟨i, k⟩ | ⟨i, k⟩)
    · exact (h.tauPlus_hasLaw i k).aemeasurable
    · exact (h.tauMinus_hasLaw i k).aemeasurable
  have hZ_map : P.map (fun ω idx ↦ Z idx ω) =
      Measure.infinitePi
        (Sum.elim (fun ik : ℕ × ℕ ↦ μPlus ik.1) (fun ik : ℕ × ℕ ↦ μMinus ik.1)) := by
    rw [h.waiting_iIndep.map_fun_eq_infinitePi_map₀' hZ_ae]
    congr 1
    ext idx s hs
    cases idx with
    | inl ik => rw [(h.tauPlus_hasLaw ik.1 ik.2).map_eq]; rfl
    | inr ik => rw [(h.tauMinus_hasLaw ik.1 ik.2).map_eq]; rfl
  have hW_comp : W = ⇑waitingSumEquiv ∘ (fun ω idx ↦ Z idx ω) := by
    ext ω ik <;> rfl
  have hW_map : P.map W =
      (Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1).prod
        (Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1) := by
    rw [hW_comp, ← AEMeasurable.map_map_of_aemeasurable waitingSumEquiv.measurable.aemeasurable
        (aemeasurable_pi_iff.mpr hZ_ae), hZ_map, infinitePi_map_waitingSumEquiv]
  rw [show toCanonicalCtrwSpace X τPlus τMinus = fun ω ↦ (fun n ↦ X n ω, W ω) from
      funext (toCanonicalCtrwSpace_def X τPlus τMinus),
    h.chain_indep_waiting.map_prod_eq_prod_map_map h.chain_hasLaw.aemeasurable hW_ae,
    h.chain_hasLaw.map_eq, hW_map, canonicalCtrwMeasure_def]

/-- The embedding `toCanonicalCtrwSpace` has law `canonicalCtrwMeasure` under `P`. -/
lemma IsBirthDeathCTRW.hasLaw_toCanonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus) :
    HasLaw (toCanonicalCtrwSpace X τPlus τMinus)
      (canonicalCtrwMeasure ν₀ p μPlus μMinus) P where
  aemeasurable := h.aemeasurable_toCanonical
  map_eq := h.map_eq_canonicalCtrwMeasure

/-! ### 3. Deterministic Pullback and Distributional Invariance -/

section DeterministicPullback

variable {Ω : Type*} (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)

/-- Step durations coincide with the pullback of canonical step durations. -/
lemma ctrwStepDuration_eq_canonical_comp (k : ℕ) (ω : Ω) :
    ctrwStepDuration X τPlus τMinus k ω =
      ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus k
        (toCanonicalCtrwSpace X τPlus τMinus ω) := (rfl)

/-- Jump epochs coincide with the pullback of canonical jump epochs. -/
lemma ctrwJumpTime_eq_canonical_comp (k : ℕ) (ω : Ω) :
    ctrwJumpTime X τPlus τMinus k ω =
      ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus k
        (toCanonicalCtrwSpace X τPlus τMinus ω) := (rfl)

/-- Continuous-time paths coincide with the pullback of `canonicalCtrwPath`. -/
lemma ctrwPath_eq_canonical_comp (t : ℝ) (ω : Ω) :
    ctrwPath X τPlus τMinus t ω =
      canonicalCtrwPath t (toCanonicalCtrwSpace X τPlus τMinus ω) := (rfl)

/-- Discrete hitting steps coincide with the pullback of canonical hitting steps. -/
lemma chainHitStep_eq_canonical_comp (n : ℕ) (ω : Ω) :
    chainHitStep X n ω =
      chainHitStep canonicalChain n (toCanonicalCtrwSpace X τPlus τMinus ω) := (rfl)

/-- First hitting times coincide with the pullback of `canonicalCtrwHitTime`. -/
lemma ctrwHitTime_eq_canonicalCtrwHitTime_comp (n : ℕ) (ω : Ω) :
    ctrwHitTime X τPlus τMinus n ω =
      canonicalCtrwHitTime n (toCanonicalCtrwSpace X τPlus τMinus ω) := (rfl)

/-- The moment of explosion coincides with the pullback of `canonicalCtrwExplosionTime`. -/
lemma ctrwExplosionTime_eq_canonicalCtrwExplosionTime_comp (ω : Ω) :
    ctrwExplosionTime X τPlus τMinus ω =
      canonicalCtrwExplosionTime (toCanonicalCtrwSpace X τPlus τMinus ω) := (rfl)

end DeterministicPullback

private noncomputable def canonicalCtrwExplosionTimeMeas : CanonicalCtrwSpace → ℝ≥0∞ :=
  fun ω ↦ liminf (fun n : ℕ ↦ canonicalCtrwHitTimeMeas n ω) atTop

private lemma measurable_canonicalCtrwExplosionTimeMeas :
    Measurable canonicalCtrwExplosionTimeMeas :=
  Measurable.liminf measurable_canonicalCtrwHitTimeMeas

private lemma ae_canonicalCtrwExplosionTime_eq_meas {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    canonicalCtrwExplosionTime =ᵐ[canonicalCtrwMeasure ν₀ p μPlus μMinus]
      canonicalCtrwExplosionTimeMeas := by
  filter_upwards [ae_canonicalCtrw_tau_pos hμ] with ω hpos
  exact liminf_congr (Filter.Eventually.of_forall fun n ↦ canonicalCtrwHitTime_eq_meas_of_pos hpos)

/-- For any `IsBirthDeathCTRW` realization, the initial state distribution `ν₀` is a probability
measure. -/
lemma IsBirthDeathCTRW.isProbabilityMeasure_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus) :
    IsProbabilityMeasure ν₀ := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : IsProbabilityMeasure (markovChainLaw ν₀ (birthDeathKernel p)) := by
    rw [← h.chain_hasLaw.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff h.chain_hasLaw.aemeasurable).mpr
      h.isProbabilityMeasure
  rw [← TauCeti.Probability.markovChainLaw_map_eval_zero (ν := ν₀) (κ := birthDeathKernel p)]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr
    this

/-- Almost surely under `P`, all directional waiting times `τPlus i k` and `τMinus i k` are
strictly positive. -/
lemma IsBirthDeathCTRW.ae_tau_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) :
    ∀ᵐ ω ∂P, ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
  have hplus : ∀ᵐ ω ∂P, 0 < τPlus i k ω := by
    rw [ae_iff, show {ω | ¬0 < τPlus i k ω} = τPlus i k ⁻¹' (Ioi 0)ᶜ from by ext; simp,
      ← Measure.map_apply_of_aemeasurable (h.tauPlus_hasLaw i k).aemeasurable
        measurableSet_Ioi.compl,
      (h.tauPlus_hasLaw i k).map_eq, prob_compl_eq_zero_iff measurableSet_Ioi]
    exact hμ.2.2.1 i
  have hminus : ∀ᵐ ω ∂P, 0 < τMinus i k ω := by
    rw [ae_iff, show {ω | ¬0 < τMinus i k ω} = τMinus i k ⁻¹' (Ioi 0)ᶜ from by ext; simp,
      ← Measure.map_apply_of_aemeasurable (h.tauMinus_hasLaw i k).aemeasurable
        measurableSet_Ioi.compl,
      (h.tauMinus_hasLaw i k).map_eq, prob_compl_eq_zero_iff measurableSet_Ioi]
    exact hμ.2.2.2 i
  exact hplus.and hminus

/-- Almost surely under `P`, the embedded trajectory `X` is nearest-neighbor and all waiting
times are strictly positive. -/
theorem IsBirthDeathCTRW.ae_pos_and_nearestNeighbor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    ∀ᵐ ω ∂P, IsNearestNeighborPath (fun k ↦ X k ω) ∧
      ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  let S : Set CanonicalCtrwSpace :=
    {w | IsNearestNeighborPath (fun k ↦ canonicalChain k w) ∧
      ∀ i k : ℕ, 0 < canonicalTauPlus i k w ∧ 0 < canonicalTauMinus i k w}
  have hS_nn : MeasurableSet {w : CanonicalCtrwSpace |
      IsNearestNeighborPath (fun k ↦ canonicalChain k w)} := by
    have heq : {w : CanonicalCtrwSpace | IsNearestNeighborPath (fun k ↦ canonicalChain k w)} =
        ⋂ k : ℕ, (fun w : CanonicalCtrwSpace ↦ (w.1 k, w.1 (k + 1))) ⁻¹'
          {ab : ℕ × ℕ | ab.2 = ab.1 + 1 ∨ ab.2 + 1 = ab.1} := by
      ext w; simp [isNearestNeighborPath_def, canonicalChain_def]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply (k + 1)).comp measurable_fst) MeasurableSet.of_discrete
  have hS_pos : MeasurableSet {w : CanonicalCtrwSpace |
      ∀ i k : ℕ, 0 < canonicalTauPlus i k w ∧ 0 < canonicalTauMinus i k w} := by
    have heq : {w : CanonicalCtrwSpace |
          ∀ i k : ℕ, 0 < canonicalTauPlus i k w ∧ 0 < canonicalTauMinus i k w} =
        ⋂ i : ℕ, ⋂ k : ℕ,
          (canonicalTauPlus i k ⁻¹' Ioi 0) ∩ (canonicalTauMinus i k ⁻¹' Ioi 0) := by
      ext w; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦ ?_
    exact (((measurable_pi_apply (i, k)).comp (measurable_fst.comp measurable_snd))
      measurableSet_Ioi).inter
      (((measurable_pi_apply (i, k)).comp (measurable_snd.comp measurable_snd))
        measurableSet_Ioi)
  have hS_meas : MeasurableSet S := hS_nn.inter hS_pos
  have hae_can := ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ ν₀
  rw [← h.map_eq_canonicalCtrwMeasure] at hae_can
  exact ae_map_iff h.aemeasurable_toCanonical hS_meas |>.mp hae_can

private lemma IsBirthDeathCTRW.ae_ctrwHitTime_eq_meas_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    ctrwHitTime X τPlus τMinus n =ᵐ[P]
      canonicalCtrwHitTimeMeas n ∘ toCanonicalCtrwSpace X τPlus τMinus := by
  filter_upwards [h.ae_tau_pos hμ] with ω hpos
  rw [ctrwHitTime_eq_canonicalCtrwHitTime_comp]
  exact canonicalCtrwHitTime_eq_meas_of_pos (ω := toCanonicalCtrwSpace X τPlus τMinus ω) hpos

private lemma IsBirthDeathCTRW.ae_ctrwExplosionTime_eq_meas_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) :
    ctrwExplosionTime X τPlus τMinus =ᵐ[P]
      canonicalCtrwExplosionTimeMeas ∘ toCanonicalCtrwSpace X τPlus τMinus := by
  filter_upwards [h.ae_tau_pos hμ] with ω hpos
  rw [ctrwExplosionTime_eq_canonicalCtrwExplosionTime_comp]
  exact liminf_congr (Filter.Eventually.of_forall fun n ↦
    canonicalCtrwHitTime_eq_meas_of_pos (ω := toCanonicalCtrwSpace X τPlus τMinus ω) hpos)

/-- Each continuous hitting time `ctrwHitTime X τPlus τMinus n` is `AEMeasurable` under `P`. -/
lemma IsBirthDeathCTRW.aemeasurable_ctrwHitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    AEMeasurable (ctrwHitTime X τPlus τMinus n) P :=
  ((measurable_canonicalCtrwHitTimeMeas n).comp_aemeasurable h.aemeasurable_toCanonical).congr
    (h.ae_ctrwHitTime_eq_meas_comp hμ n).symm

/-- The explosion time `ctrwExplosionTime X τPlus τMinus` is `AEMeasurable` under `P`. -/
lemma IsBirthDeathCTRW.aemeasurable_ctrwExplosionTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) :
    AEMeasurable (ctrwExplosionTime X τPlus τMinus) P :=
  (measurable_canonicalCtrwExplosionTimeMeas.comp_aemeasurable h.aemeasurable_toCanonical).congr
    (h.ae_ctrwExplosionTime_eq_meas_comp hμ).symm

/-- The pushforward law of `ctrwHitTime X τPlus τMinus n` under `P` equals that of
`canonicalCtrwHitTime n` under `canonicalCtrwMeasure`. -/
theorem IsBirthDeathCTRW.map_ctrwHitTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    P.map (ctrwHitTime X τPlus τMinus n) =
      (canonicalCtrwMeasure ν₀ p μPlus μMinus).map (canonicalCtrwHitTime n) := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  rw [Measure.map_congr (h.ae_ctrwHitTime_eq_meas_comp hμ n),
    ← AEMeasurable.map_map_of_aemeasurable (measurable_canonicalCtrwHitTimeMeas n).aemeasurable
      h.aemeasurable_toCanonical,
    h.map_eq_canonicalCtrwMeasure,
    Measure.map_congr (ae_canonicalCtrwHitTime_eq_meas_of_wait hμ n).symm]

/-- The pushforward law of `ctrwExplosionTime X τPlus τMinus` under `P` equals that of
`canonicalCtrwExplosionTime` under `canonicalCtrwMeasure`. -/
theorem IsBirthDeathCTRW.map_ctrwExplosionTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) :
    P.map (ctrwExplosionTime X τPlus τMinus) =
      (canonicalCtrwMeasure ν₀ p μPlus μMinus).map canonicalCtrwExplosionTime := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  rw [Measure.map_congr (h.ae_ctrwExplosionTime_eq_meas_comp hμ),
    ← AEMeasurable.map_map_of_aemeasurable
      measurable_canonicalCtrwExplosionTimeMeas.aemeasurable h.aemeasurable_toCanonical,
    h.map_eq_canonicalCtrwMeasure,
    Measure.map_congr (ae_canonicalCtrwExplosionTime_eq_meas hμ).symm]

private lemma IsBirthDeathCTRW.prob_ctrwHitTime_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    P {ω | ctrwHitTime X τPlus τMinus n ω ∈ S} =
      canonicalCtrwMeasure ν₀ p μPlus μMinus {ω | canonicalCtrwHitTime n ω ∈ S} := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  change P ((ctrwHitTime X τPlus τMinus n) ⁻¹' S) =
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) ((canonicalCtrwHitTime n) ⁻¹' S)
  rw [← Measure.map_apply_of_aemeasurable (h.aemeasurable_ctrwHitTime hμ n) hS,
    ← Measure.map_apply_of_aemeasurable (aemeasurable_canonicalCtrwHitTime hμ n) hS,
    h.map_ctrwHitTime hμ n]

private lemma IsBirthDeathCTRW.prob_ctrwExplosionTime_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    P {ω | ctrwExplosionTime X τPlus τMinus ω ∈ S} =
      canonicalCtrwMeasure ν₀ p μPlus μMinus {ω | canonicalCtrwExplosionTime ω ∈ S} := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  change P ((ctrwExplosionTime X τPlus τMinus) ⁻¹' S) =
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) (canonicalCtrwExplosionTime ⁻¹' S)
  rw [← Measure.map_apply_of_aemeasurable (h.aemeasurable_ctrwExplosionTime hμ) hS,
    ← Measure.map_apply_of_aemeasurable (aemeasurable_canonicalCtrwExplosionTime hμ) hS,
    h.map_ctrwExplosionTime hμ]

/-- Tail probability equality `P(σ_n > C) = P_can(σ_n > C)` for an arbitrary CTRW realization. -/
theorem IsBirthDeathCTRW.prob_ctrwHitTime_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) (C : ℝ) :
    P {ω | ENNReal.ofReal C < ctrwHitTime X τPlus τMinus n ω} =
      canonicalCtrwMeasure ν₀ p μPlus μMinus {ω | ENNReal.ofReal C < canonicalCtrwHitTime n ω} :=
  h.prob_ctrwHitTime_mem hμ n measurableSet_Ioi

/-- Real-valued tail probability equality `P.real(σ_n > C) = P_can.real(σ_n > C)`. -/
theorem IsBirthDeathCTRW.probReal_ctrwHitTime_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) (C : ℝ) :
    P.real {ω | ENNReal.ofReal C < ctrwHitTime X τPlus τMinus n ω} =
      (canonicalCtrwMeasure ν₀ p μPlus μMinus).real
        {ω | ENNReal.ofReal C < canonicalCtrwHitTime n ω} := by
  simp only [Measure.real_def, h.prob_ctrwHitTime_gt hμ n C]

/-- Real-valued tail probability equality `P.real(σ_0 > C) = P_can.real(σ_0 > C)` for hitting
`0`. -/
theorem IsBirthDeathCTRW.probReal_ctrwHitTime_zero_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) (C : ℝ) :
    P.real {ω | ENNReal.ofReal C < ctrwHitTime X τPlus τMinus 0 ω} =
      (canonicalCtrwMeasure ν₀ p μPlus μMinus).real
        {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} :=
  h.probReal_ctrwHitTime_gt hμ 0 C

/-- Explosion probability equality `P(σ_∞ < ∞) = P_can(σ_∞ < ∞)` for an arbitrary CTRW
realization. -/
theorem IsBirthDeathCTRW.prob_ctrwExplosionTime_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) :
    P {ω | ctrwExplosionTime X τPlus τMinus ω < ⊤} =
      canonicalCtrwMeasure ν₀ p μPlus μMinus {ω | canonicalCtrwExplosionTime ω < ⊤} :=
  h.prob_ctrwExplosionTime_mem hμ measurableSet_Iio

/-- Non-explosion probability equality `P(σ_∞ = ∞) = P_can(σ_∞ = ∞)` for an arbitrary CTRW
realization. -/
theorem IsBirthDeathCTRW.prob_ctrwExplosionTime_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) :
    P {ω | ctrwExplosionTime X τPlus τMinus ω = ⊤} =
      canonicalCtrwMeasure ν₀ p μPlus μMinus {ω | canonicalCtrwExplosionTime ω = ⊤} :=
  h.prob_ctrwExplosionTime_mem hμ (measurableSet_singleton ⊤)

/-- Equivalence between `P(σ_∞ < ∞) = 0` and `P(σ_∞ = ∞) = 1` for an arbitrary CTRW
realization. -/
theorem IsBirthDeathCTRW.prob_ctrwExplosionTime_lt_top_eq_zero_iff {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hμ : WaitingLawsValid μPlus μMinus) :
    P {ω | ctrwExplosionTime X τPlus τMinus ω < ⊤} = 0 ↔
      P {ω | ctrwExplosionTime X τPlus τMinus ω = ⊤} = 1 := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  rw [h.prob_ctrwExplosionTime_lt_top hμ, h.prob_ctrwExplosionTime_eq_top hμ]
  let E : Set CanonicalCtrwSpace := {w | canonicalCtrwExplosionTimeMeas w < ⊤}
  have hE : MeasurableSet E := measurableSet_lt measurable_canonicalCtrwExplosionTimeMeas
    measurable_const
  have h1 : canonicalCtrwMeasure ν₀ p μPlus μMinus {w | canonicalCtrwExplosionTime w < ⊤} =
      canonicalCtrwMeasure ν₀ p μPlus μMinus E :=
    measure_congr ((ae_canonicalCtrwExplosionTime_eq_meas hμ).mono fun w hw ↦
      by simp [E, hw])
  have h2 : canonicalCtrwMeasure ν₀ p μPlus μMinus {w | canonicalCtrwExplosionTime w = ⊤} =
      canonicalCtrwMeasure ν₀ p μPlus μMinus Eᶜ :=
    measure_congr ((ae_canonicalCtrwExplosionTime_eq_meas hμ).mono fun w hw ↦
      by simp [E, hw, not_lt, top_le_iff])
  rw [h1, h2, prob_compl_eq_one_iff hE]

end Papers.arxiv_2511_11076
