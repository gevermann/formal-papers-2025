module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17717.LySimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Chronogram-to-One-Way Simulation (`arxiv-2510.17717`, Section 3.1)

Formalizes the two Markov filtering claims (`cl:good_event_minus_i`, `main.tex:625-653`;
`cl:good_event`, `main.tex:658-684`) and the main dynamic-to-one-way simulation theorem
(`thm:simulation`, `main.tex:590-601, 686-702`) for the Generalized Multiphase Problem on
`DynamicGMPDS`.

## Main definitions

* `Papers.arxiv_2510_17717.goodQuerySet1`: query subset `𝒬ᵢ` determined by `(Svec⁻ⁱ, T₋ᵢ)`.
* `Papers.arxiv_2510_17717.goodQuerySet2`: balanced query subset `𝒬'ᵢ ⊆ 𝒬ᵢ` determined by
  `(Svec, T₋ᵢ)`.
* `Papers.arxiv_2510_17717.unifFinsetPMF`: uniform distribution on a nonempty `Finset`.

## Main results

* `Papers.arxiv_2510_17717.cl_good_event_minus_i`: epoch selection and first filter `Eᵢ¹`
  (`cl:good_event_minus_i`).
* `Papers.arxiv_2510_17717.cl_good_event`: second filter `Eᵢ² ⊆ Eᵢ¹` on `Svecⁱ`
  (`cl:good_event`).
* `Papers.arxiv_2510_17717.thm_simulation`: dynamic chronogram to one-way communication
  simulation (`thm:simulation`).
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.CellProbe Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Product Distribution Helpers and Uniform Distribution on a Nonempty Finset -/

/-- Uniform distribution on a nonempty finset `s : Finset α`, viewed as `PMF {a // a ∈ s}`. -/
@[expose] noncomputable def unifFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    PMF {a : α // a ∈ s} :=
  have : Nonempty {a : α // a ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  PMF.uniformOfFintype {a : α // a ∈ s}

theorem unifFinsetPMF_toReal {α : Type*} (s : Finset α) (hs : s.Nonempty) (x : {a : α // a ∈ s}) :
    (unifFinsetPMF s hs x).toReal = (s.card : ℝ)⁻¹ := by
  have : Nonempty {a : α // a ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  dsimp only [unifFinsetPMF]
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_coe]

/-- Reassemble a query table `Fin m → EpochInput` from epoch `i` and all other epochs `-i`. -/
@[expose] def mergeSvec {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ} (i : Fin ℓ)
    (sEpoch : Fin m → Fin (epochSize i) → (Fin k → Bool))
    (sOther : Fin m → OtherEpochs epochSize k i) : Fin m → EpochInput epochSize k :=
  fun q => mergeEpoch i (sEpoch q) (sOther q)

/-- Product distribution on `OtherEpochs epochSize k i` induced by per-epoch distributions `μEp`. -/
@[expose] noncomputable def otherEpochsPMF {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (μEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool))) (i : Fin ℓ) :
    PMF (OtherEpochs epochSize k i) :=
  PMF.pi fun j : {j : Fin ℓ // j ≠ i} => μEp j.1

theorem otherEpochsPMF_eq_pi {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (μEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool))) (i : Fin ℓ) :
    otherEpochsPMF μEp i = PMF.pi fun j : {j : Fin ℓ // j ≠ i} => μEp j.1 := rfl

/-- Product distribution on `(Fin m → OtherEpochs) × OtherEpochs` for `(Svec⁻ⁱ, T₋ᵢ)`. -/
@[expose] noncomputable def otherPairPMF (m : ℕ) {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool))) (i : Fin ℓ) :
    PMF ((Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) :=
  (PMF.pi fun _ : Fin m => otherEpochsPMF μSEp i).bind fun sO =>
    (otherEpochsPMF μTEp i).map (sO, ·)

private theorem epochSplit_equiv_sum {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (μEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool))) (i : Fin ℓ)
    (g : EpochInput epochSize k → ℝ) :
    ∑ x : EpochInput epochSize k, (PMF.pi μEp x).toReal * g x =
      ∑ xO : OtherEpochs epochSize k i, ∑ xi : Fin (epochSize i) → (Fin k → Bool),
        (otherEpochsPMF μEp i xO).toReal * (μEp i xi).toReal * g (mergeEpoch i xi xO) := by
  let e : EpochInput epochSize k ≃
      OtherEpochs epochSize k i × (Fin (epochSize i) → (Fin k → Bool)) :=
    { toFun := fun x => (dropEpoch i x, x i)
      invFun := fun p => mergeEpoch i p.2 p.1
      left_inv := fun x => mergeEpoch_dropEpoch i x
      right_inv := fun ⟨xO, xi⟩ =>
        Prod.ext (funext fun j => mergeEpoch_ne j.2 xi xO) (mergeEpoch_self i xi xO) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xO _ => Finset.sum_congr rfl fun xi _ => ?_
  have hwt : (PMF.pi μEp (mergeEpoch i xi xO)).toReal =
      (otherEpochsPMF μEp i xO).toReal * (μEp i xi).toReal := by
    dsimp only [otherEpochsPMF]
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · symm
      refine Finset.prod_bij (fun (j : {j : Fin ℓ // j ≠ i}) _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro j _; simp [mergeEpoch_ne j.2]
    · simp [mergeEpoch_self]
  dsimp only [e, Equiv.coe_fn_symm_mk]
  rw [hwt]

private theorem svecSplit_equiv_sum {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (μSEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool))) (i : Fin ℓ)
    (g : (Fin m → EpochInput epochSize k) → ℝ) :
    ∑ Svec : Fin m → EpochInput epochSize k,
        (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal * g Svec =
      ∑ sO : Fin m → OtherEpochs epochSize k i,
        ∑ sEp : Fin m → Fin (epochSize i) → (Fin k → Bool),
          (PMF.pi (fun _ : Fin m => otherEpochsPMF μSEp i) sO).toReal *
            (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * g (mergeSvec i sEp sO) := by
  let e : (Fin m → EpochInput epochSize k) ≃
      (Fin m → OtherEpochs epochSize k i) × (Fin m → Fin (epochSize i) → (Fin k → Bool)) :=
    { toFun := fun Svec => (fun q => dropEpoch i (Svec q), fun q => Svec q i)
      invFun := fun p => mergeSvec i p.2 p.1
      left_inv := fun Svec => funext fun q => mergeEpoch_dropEpoch i (Svec q)
      right_inv := fun ⟨sO, sEp⟩ =>
        Prod.ext (funext fun q => funext fun j => mergeEpoch_ne j.2 (sEp q) (sO q))
          (funext fun q => mergeEpoch_self i (sEp q) (sO q)) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sO _ => Finset.sum_congr rfl fun sEp _ => ?_
  have hwt : (PMF.pi (fun _ : Fin m => PMF.pi μSEp) (mergeSvec i sEp sO)).toReal =
      (PMF.pi (fun _ : Fin m => otherEpochsPMF μSEp i) sO).toReal *
        (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal := by
    rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    dsimp only [otherEpochsPMF, mergeSvec]
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · symm
      refine Finset.prod_bij (fun (j : {j : Fin ℓ // j ≠ i}) _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro j _; simp [mergeEpoch_ne j.2]
    · simp [mergeEpoch_self]
  dsimp only [e, Equiv.coe_fn_symm_mk]
  rw [hwt]

private theorem otherPairPMF_toReal {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool))) (i : Fin ℓ)
    (p : (Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) :
    (otherPairPMF m μSEp μTEp i p).toReal =
      (PMF.pi (fun _ : Fin m => otherEpochsPMF μSEp i) p.1).toReal *
        (otherEpochsPMF μTEp i p.2).toReal := by
  dsimp only [otherPairPMF]
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single p.1]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single p.2]
    · simp [ENNReal.toReal_mul]
    · intro t _ hne
      have : p ≠ (p.1, t) := fun h => hne (congrArg Prod.snd h).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ p.2) h
  · intro s _ hne
    have h0 : ((otherEpochsPMF μTEp i).map (s, ·)) p = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun t _ => ?_
      have : p ≠ (s, t) := fun h => hne (congrArg Prod.fst h).symm
      simp [this]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ p.1) h

private theorem otherPairPMF_map_eval {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool))) (i : Fin ℓ) (q : Fin m) :
    (otherPairPMF m μSEp μTEp i).map (fun p => (p.1 q, p.2)) =
      (otherEpochsPMF μSEp i).bind fun sO => (otherEpochsPMF μTEp i).map (sO, ·) := by
  dsimp only [otherPairPMF]
  rw [PMF.map_bind]
  have hinner (sO : Fin m → OtherEpochs epochSize k i) :
      ((otherEpochsPMF μTEp i).map (sO, ·)).map (fun p => (p.1 q, p.2)) =
        (otherEpochsPMF μTEp i).map (sO q, ·) := by
    rw [PMF.map_comp]; rfl
  simp_rw [hinner]
  have hpi := PMF.pi_map_eval (fun _ : Fin m => otherEpochsPMF μSEp i) q
  conv_rhs => rw [← hpi, PMF.bind_map]
  rfl

/-! ### Good Query Sets `𝒬ᵢ` and `𝒬'ᵢ` (`main.tex:626-684`) -/

/-- Good query subset `𝒬ᵢ ⊆ Fin m` determined by `(Svec⁻ⁱ, T₋ᵢ)` (`main.tex:626-629`). -/
@[expose] noncomputable def goodQuerySet1 {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool) (i : Fin ℓ)
    (μSi μTi : PMF (Fin (epochSize i) → (Fin k → Bool))) (β δ_err : ℝ) (C : ℕ)
    (sO : Fin m → OtherEpochs epochSize k i) (tO : OtherEpochs epochSize k i) : Finset (Fin m) :=
  let _ := Classical.decPred (fun q : Fin m => IsGoodSlice f i μSi μTi β δ_err C (sO q) tO)
  Finset.univ.filter fun q : Fin m => IsGoodSlice f i μSi μTi β δ_err C (sO q) tO

/-- Balanced good query subset `𝒬'ᵢ ⊆ 𝒬ᵢ` determined by `(Svec⁻ⁱ, T₋ᵢ, Svecⁱ)`
(`main.tex:659-662`). -/
@[expose] noncomputable def goodQuerySet2 {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool) (i : Fin ℓ)
    (μSi μTi : PMF (Fin (epochSize i) → (Fin k → Bool))) (β δ_err : ℝ) (C : ℕ)
    (sO : Fin m → OtherEpochs epochSize k i) (tO : OtherEpochs epochSize k i)
    (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) : Finset (Fin m) :=
  let _ := Classical.decPred (fun q : Fin m =>
    |meanSign (epochSlice f i (sO q) tO) μTi (sEp q)| ≤ (1 - β) / (1 + β))
  (goodQuerySet1 f i μSi μTi β δ_err C sO tO).filter fun q =>
    |meanSign (epochSlice f i (sO q) tO) μTi (sEp q)| ≤ (1 - β) / (1 + β)

theorem goodQuerySet2_subset_goodQuerySet1 {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool) (i : Fin ℓ)
    (μSi μTi : PMF (Fin (epochSize i) → (Fin k → Bool))) (β δ_err : ℝ) (C : ℕ)
    (sO : Fin m → OtherEpochs epochSize k i) (tO : OtherEpochs epochSize k i)
    (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) :
    goodQuerySet2 f i μSi μTi β δ_err C sO tO sEp ⊆
      goodQuerySet1 f i μSi μTi β δ_err C sO tO :=
  Finset.filter_subset _ _

/-! ### Claim 1: First Markov Filter `Eᵢ¹` (`cl:good_event_minus_i`, `main.tex:625-653`) -/

/-- **Claim (`cl:good_event_minus_i`, `main.tex:625-653`)**: for any dynamic chronogram data
structure `D` with average total query time `≤ t_tot` on a function `f` that is hard on all epochs
in `[ℓ/3, 5ℓ/6]` (`ℓ ≥ 6`), there exists an epoch `i ∈ [ℓ/3, 5ℓ/6]` and an event `E₁` depending
only on `(Svec⁻ⁱ, T₋ᵢ)` such that:
1. `Pr[E₁] ≥ g_i / 2`;
2. on `E₁`, `|𝒬ᵢ| ≥ g_i * m / 2` and every `q ∈ 𝒬ᵢ` satisfies `IsGoodSlice`;
3. conditioned on `E₁` and `q ~ Unif(𝒬ᵢ)`, `E[τ_q] ≤ 8 t_tot / (g_i² ℓ)` and
   `E[τ_tot] ≤ 4 t_tot / g_i²`. -/
theorem cl_good_event_minus_i {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k cells w : ℕ}
    (hm : 0 < m) (hℓ : 6 ≤ ℓ)
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool)))
    (D : DynamicGMPDS m epochSize k cells w)
    {t_tot g_i β δ_err : ℝ} (C_ep : Fin ℓ → ℕ)
    (ht_tot_nn : 0 ≤ t_tot) (hg0 : 0 < g_i) (hg1 : g_i ≤ 1)
    (havg : ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * (D.totalProbes Svec T q : ℝ) ≤ t_tot)
    (hhard : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      IsHardAtEpoch f i (μSEp i) (μTEp i) (otherEpochsPMF μSEp i) (otherEpochsPMF μTEp i)
        g_i β δ_err (C_ep i)) :
    ∃ (i : Fin ℓ) (_ : ℓ / 3 ≤ i.1 ∧ i.1 ≤ 5 * ℓ / 6),
      let C := C_ep i
      let E₁ : Finset ((Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) :=
        Finset.univ.filter fun p =>
          g_i * (m : ℝ) / 2 ≤ ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)
      let μO := otherPairPMF m μSEp μTEp i
      let probE₁ : ℝ := ∑ p ∈ E₁, (μO p).toReal
      g_i / 2 ≤ probE₁ ∧
      (∀ p ∈ E₁,
        g_i * (m : ℝ) / 2 ≤ ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ∧
        ∀ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
          IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C (p.1 q) p.2) ∧
      (∑ p ∈ E₁, ((μO p).toReal / probE₁) *
        ∑ sEp : Fin m → Fin (epochSize i) → (Fin k → Bool),
        ∑ ti : Fin (epochSize i) → (Fin k → Bool),
          (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
            (D.epochProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) i q : ℝ) ≤
        8 * t_tot / (g_i ^ 2 * (ℓ : ℝ))) ∧
      (∑ p ∈ E₁, ((μO p).toReal / probE₁) *
        ∑ sEp : Fin m → Fin (epochSize i) → (Fin k → Bool),
        ∑ ti : Fin (epochSize i) → (Fin k → Bool),
          (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
            (D.totalProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q : ℝ) ≤
        4 * t_tot / g_i ^ 2) := by
  classical
  -- Step 1: Select an epoch `i ∈ [ℓ/3, 5ℓ/6]` with `E[τ_q] ≤ 2 * t_tot / ℓ`.
  let Iep : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ => ℓ / 3 ≤ i.1 ∧ i.1 ≤ 5 * ℓ / 6
  have hIep_card : ℓ ≤ 2 * Iep.card := by
    have hbij : Iep.card = (Finset.Icc (ℓ / 3) (5 * ℓ / 6)).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
        have hlt : a < ℓ := by omega
        exact ⟨⟨a, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Icc]
    omega
  have hIep_ne : Iep.Nonempty := Finset.card_pos.mp (by omega)
  let expEp (i : Fin ℓ) : ℝ :=
    ∑ q : Fin m, (m : ℝ)⁻¹ *
      ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
        (PMF.pi μTEp T).toReal * (D.epochProbes Svec T i q : ℝ)
  have hsum_ep : ∑ i ∈ Iep, expEp i ≤ t_tot := by
    calc ∑ i ∈ Iep, expEp i
        = ∑ q : Fin m, (m : ℝ)⁻¹ *
            ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
              (PMF.pi μTEp T).toReal * (∑ i ∈ Iep, (D.epochProbes Svec T i q : ℝ)) := by
          dsimp only [expEp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Svec _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ q : Fin m, (m : ℝ)⁻¹ *
            ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
              (PMF.pi μTEp T).toReal * (D.totalProbes Svec T q : ℝ) := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun Svec _ => Finset.sum_le_sum fun T _ =>
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          have hsub : ∑ i ∈ Iep, (D.epochProbes Svec T i q : ℝ) ≤
              ∑ i : Fin ℓ, (D.epochProbes Svec T i q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Iep)
              fun _ _ _ => Nat.cast_nonneg _
          exact hsub.trans (by exact_mod_cast D.sum_epochProbes_le_totalProbes Svec T q)
      _ ≤ t_tot := havg
  have hex_i : ∃ i ∈ Iep, expEp i ≤ 2 * t_tot / (ℓ : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : (Iep.card : ℝ) * (2 * t_tot / (ℓ : ℝ)) < ∑ i ∈ Iep, expEp i := by
      calc (Iep.card : ℝ) * (2 * t_tot / (ℓ : ℝ))
          = ∑ _i ∈ Iep, (2 * t_tot / (ℓ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ i ∈ Iep, expEp i := Finset.sum_lt_sum_of_nonempty hIep_ne hall
    have hge : t_tot ≤ (Iep.card : ℝ) * (2 * t_tot / (ℓ : ℝ)) := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      have hcard_r : (ℓ : ℝ) ≤ 2 * (Iep.card : ℝ) := by exact_mod_cast hIep_card
      calc t_tot = (ℓ : ℝ) * (t_tot / (ℓ : ℝ)) := by field_simp
        _ ≤ (2 * (Iep.card : ℝ)) * (t_tot / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_r (div_nonneg ht_tot_nn hℓ_pos.le)
        _ = (Iep.card : ℝ) * (2 * t_tot / (ℓ : ℝ)) := by ring
    linarith
  obtain ⟨i, hi_mem, hi_ep⟩ := hex_i
  have hi_range : ℓ / 3 ≤ i.1 ∧ i.1 ≤ 5 * ℓ / 6 := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, hi_range, ?_⟩
  set C := C_ep i
  set E₁ : Finset ((Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) :=
    Finset.univ.filter fun p =>
      g_i * (m : ℝ) / 2 ≤ ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)
  set μO := otherPairPMF m μSEp μTEp i
  set probE₁ : ℝ := ∑ p ∈ E₁, (μO p).toReal
  -- Step 2: Markov on `E₁` gives `probE₁ ≥ g_i / 2`.
  have hprobE₁ : g_i / 2 ≤ probE₁ := by
    have hgood_q (q : Fin m) :
        g_i ≤ ∑ p, (μO p).toReal *
          (if q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 then (1 : ℝ) else 0) := by
      have hh := (isHardAtEpoch_iff ..).mp (hhard i hi_range.1 hi_range.2)
      rw [← otherPairPMF_map_eval μSEp μTEp i q] at hh
      refine hh.trans_eq ?_
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ x)
          (Set.indicator_le_self _ _ x))]
      have hterm (x : OtherEpochs epochSize k i × OtherEpochs epochSize k i) :
          (Set.indicator {p | IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C p.1 p.2}
            ((μO.map fun p => (p.1 q, p.2))) x).toReal =
          ∑ p, (μO p).toReal *
            (if (p.1 q, p.2) = x ∧ IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C x.1 x.2
              then (1 : ℝ) else 0) := by
        by_cases hx : IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C x.1 x.2
        · rw [Set.indicator_of_mem hx, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases heq : (p.1 q, p.2) = x
          · simp [heq, hx]
          · rw [ite_eq_right (fun h => heq h.symm), ite_eq_right (fun h => heq h.1),
              ENNReal.toReal_zero, mul_zero]
        · rw [Set.indicator_of_notMem hx, ENNReal.toReal_zero]
          symm
          exact Finset.sum_eq_zero fun p _ => by simp [hx]
      change (∑ x, (Set.indicator {p | IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C p.1 p.2}
        (μO.map fun p => (p.1 q, p.2)) x).toReal) = _
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (p.1 q, p.2)]
      · by_cases hg : IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C (p.1 q) p.2 <;>
          simp [goodQuerySet1, hg]
      · intro x _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexp_card : g_i * (m : ℝ) ≤
        ∑ p, (μO p).toReal *
          ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) := by
      have h1 : g_i * (m : ℝ) ≤ ∑ q : Fin m, ∑ p, (μO p).toReal *
          (if q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 then (1 : ℝ) else 0) := by
        calc g_i * (m : ℝ) = ∑ _q : Fin m, g_i := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun q _ => hgood_q q
      refine h1.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, Finset.sum_boole]
      simp
    have hsplit_upper :
        ∑ p, (μO p).toReal * ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
        probE₁ * (m : ℝ) + (1 - probE₁) * (g_i * (m : ℝ) / 2) := by
      rw [← Finset.sum_add_sum_compl E₁]
      have h1 : ∑ p ∈ E₁, (μO p).toReal *
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
          probE₁ * (m : ℝ) := by
        calc _ ≤ ∑ p ∈ E₁, (μO p).toReal * (m : ℝ) :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
                (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
                ENNReal.toReal_nonneg
          _ = probE₁ * (m : ℝ) := (Finset.sum_mul _ _ _).symm
      have hcompl_sum : ∑ p ∈ E₁ᶜ, (μO p).toReal = 1 - probE₁ := by
        have htot : (∑ p ∈ E₁, (μO p).toReal) + ∑ p ∈ E₁ᶜ, (μO p).toReal = 1 := by
          rw [Finset.sum_add_sum_compl, sum_toReal]
        dsimp only [probE₁]; linarith
      have h2 : ∑ p ∈ E₁ᶜ, (μO p).toReal *
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
          (1 - probE₁) * (g_i * (m : ℝ) / 2) := by
        calc _ ≤ ∑ p ∈ E₁ᶜ, (μO p).toReal * (g_i * (m : ℝ) / 2) := by
              refine Finset.sum_le_sum fun p hp =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hnot : ¬ g_i * (m : ℝ) / 2 ≤
                  ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) := by
                have hmem := Finset.mem_compl.mp hp
                intro hge
                exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hge⟩)
              linarith
          _ = (1 - probE₁) * (g_i * (m : ℝ) / 2) := by rw [← Finset.sum_mul, hcompl_sum]
      linarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hprob_ge : g_i / (2 - g_i) ≤ probE₁ := by
      have hden : 0 < 2 - g_i := by linarith
      rw [div_le_iff₀ hden]
      nlinarith
    have h2g : g_i / 2 ≤ g_i / (2 - g_i) :=
      div_le_div_of_nonneg_left hg0.le (by linarith) (by linarith)
    linarith
  have hprobE₁_pos : 0 < probE₁ := lt_of_lt_of_le (by positivity) hprobE₁
  -- Generic conditioning multiplier `(4 / g_i^2)` for any nonnegative function `F`.
  have hcond_le (F : (Fin m → EpochInput epochSize k) → EpochInput epochSize k → Fin m → ℝ)
      (hF_nn : ∀ Svec T q, 0 ≤ F Svec T q) :
      ∑ p ∈ E₁, ((μO p).toReal / probE₁) *
        ∑ sEp : Fin m → Fin (epochSize i) → (Fin k → Bool),
        ∑ ti : Fin (epochSize i) → (Fin k → Bool),
          (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
            F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q ≤
      (4 / g_i ^ 2) *
        ∑ q : Fin m, (m : ℝ)⁻¹ *
          ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
            (PMF.pi μTEp T).toReal * F Svec T q := by
    have hinv_p : probE₁⁻¹ ≤ 2 / g_i := by
      rw [inv_eq_one_div, div_le_div_iff₀ hprobE₁_pos hg0]; linarith
    have hstep1 :
        ∑ p ∈ E₁, ((μO p).toReal / probE₁) *
          ∑ sEp, ∑ ti, (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
            ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
              ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q ≤
        (4 / g_i ^ 2) *
          ∑ p : (Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i,
            (μO p).toReal *
            ∑ sEp, ∑ ti, (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
              ∑ q : Fin m, (m : ℝ)⁻¹ * F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun p hp => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E₁) fun p _ _ => by
          refine mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg ?_)
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hF_nn _ _ _)))
      have hcard_ge : g_i * (m : ℝ) / 2 ≤
          ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) :=
        (Finset.mem_filter.mp hp).2
      have hcard_pos : 0 < ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) :=
        lt_of_lt_of_le (by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity) hcard_ge
      have hinv_q : ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ ≤
          (2 / g_i) * (m : ℝ)⁻¹ := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        rw [inv_eq_one_div, show (2 / g_i) * (m : ℝ)⁻¹ = 2 / (g_i * (m : ℝ)) by field_simp,
          div_le_div_iff₀ hcard_pos (by positivity)]
        linarith
      have hinner :
          ∑ sEp, ∑ ti, (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
            ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
              ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q ≤
          (2 / g_i) *
            ∑ sEp, ∑ ti, (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
              ∑ q : Fin m, (m : ℝ)⁻¹ * F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun sEp _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ti _ => ?_
        have hq_le :
            ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
              ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q ≤
            (2 / g_i) * ∑ q : Fin m, (m : ℝ)⁻¹ *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun q _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
              mul_nonneg (by positivity) (mul_nonneg (by positivity) (hF_nn _ _ _)))
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hinv_q (hF_nn _ _ _)
        calc (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
              ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
                ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
                F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q
            ≤ (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
                ((2 / g_i) * ∑ q : Fin m, (m : ℝ)⁻¹ *
                  F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q) :=
              mul_le_mul_of_nonneg_left hq_le
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          _ = (2 / g_i) * ((PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
                ∑ q : Fin m, (m : ℝ)⁻¹ *
                  F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q) := by ring
      have houter : (μO p).toReal / probE₁ ≤ (2 / g_i) * (μO p).toReal := by
        rw [div_eq_mul_inv, mul_comm (2 / g_i)]
        exact mul_le_mul_of_nonneg_left hinv_p ENNReal.toReal_nonneg
      calc ((μO p).toReal / probE₁) * _
          ≤ ((2 / g_i) * (μO p).toReal) * ((2 / g_i) * _) :=
            mul_le_mul houter hinner
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hF_nn _ _ _)))
              (by positivity)
        _ = (4 / g_i ^ 2) * ((μO p).toReal * _) := by ring
    refine hstep1.trans_eq ?_
    congr 1
    -- Reassemble `(p.1, sEp)` into `Svec` and `(p.2, ti)` into `T`!
    rw [Fintype.sum_prod_type]
    have hreasm : ∀ q : Fin m,
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * F Svec T q =
        ∑ sO : Fin m → OtherEpochs epochSize k i, ∑ tO : OtherEpochs epochSize k i,
          (μO (sO, tO)).toReal *
          ∑ sEp, ∑ ti, (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
            F (mergeSvec i sEp sO) (mergeEpoch i ti tO) q := fun q => by
      have hS := svecSplit_equiv_sum μSEp i (fun Svec =>
        ∑ T, (PMF.pi μTEp T).toReal * F Svec T q)
      have hpull : ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
            (PMF.pi μTEp T).toReal * F Svec T q =
          ∑ Svec, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
            ∑ T, (PMF.pi μTEp T).toReal * F Svec T q := by
        refine Finset.sum_congr rfl fun Svec _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
      rw [hpull, hS]
      refine Finset.sum_congr rfl fun sO _ => ?_
      have hinner (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) :
          ∑ T, (PMF.pi μTEp T).toReal * F (mergeSvec i sEp sO) T q =
            ∑ tO, ∑ ti, (otherEpochsPMF μTEp i tO).toReal * (μTEp i ti).toReal *
              F (mergeSvec i sEp sO) (mergeEpoch i ti tO) q :=
        epochSplit_equiv_sum μTEp i fun T => F (mergeSvec i sEp sO) T q
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun tO _ => ?_
      refine Finset.sum_congr rfl fun sEp _ => ?_
      refine Finset.sum_congr rfl fun ti _ => ?_
      dsimp only [μO]
      rw [otherPairPMF_toReal]
      ring
    simp_rw [hreasm, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sO _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tO _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sEp _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ti _ => ?_
    refine Finset.sum_congr rfl fun q _ => by ring
  refine ⟨hprobE₁, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨(Finset.mem_filter.mp hp).2, fun q hq => ?_⟩
    exact (Finset.mem_filter.mp hq).2
  · have h1 := hcond_le (fun Svec T q => (D.epochProbes Svec T i q : ℝ))
      (fun _ _ _ => Nat.cast_nonneg _)
    calc _ ≤ (4 / g_i ^ 2) * expEp i := h1
      _ ≤ (4 / g_i ^ 2) * (2 * t_tot / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hi_ep (by positivity)
      _ = 8 * t_tot / (g_i ^ 2 * (ℓ : ℝ)) := by ring
  · have h1 := hcond_le (fun Svec T q => (D.totalProbes Svec T q : ℝ))
      (fun _ _ _ => Nat.cast_nonneg _)
    calc _ ≤ (4 / g_i ^ 2) * t_tot := h1.trans (mul_le_mul_of_nonneg_left havg (by positivity))
      _ = 4 * t_tot / g_i ^ 2 := by ring

/-! ### Claim 2: Second Markov Filter `Eᵢ²` on `Svecⁱ` (`cl:good_event`, `main.tex:658-684`) -/

/-- **Claim (`cl:good_event`, `main.tex:658-684`)**: given `E₁` and `𝒬ᵢ` from
`cl_good_event_minus_i` with `90 * δ_err ≤ 1`, the sub-event `E₂ ⊆ E₁ × Svecⁱ` where
`|𝒬'ᵢ| ≥ (1 - 10 δ_err) |𝒬ᵢ|` satisfies:
1. for EVERY fixed `(Svec⁻ⁱ, T₋ᵢ) ∈ E₁`, `Pr_{Svecⁱ}[E₂ | Svec⁻ⁱ, T₋ᵢ] ≥ 9 / 10`
   (hence `Pr[E₂ | E₁] ≥ 9 / 10`);
2. on `E₂`, every `q ∈ 𝒬'ᵢ` is both low-discrepancy (`≤ δ_err`) and `β`-balanced;
3. conditioned on `E₂` and `q ~ Unif(𝒬'ᵢ)`, `E[τ_q] ≤ 10 t_tot / (g_i² ℓ)` and
   `E[τ_tot] ≤ 5 t_tot / g_i²`. -/
theorem cl_good_event {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k cells w : ℕ}
    (i : Fin ℓ)
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool)))
    (D : DynamicGMPDS m epochSize k cells w)
    {t_tot g_i β δ_err : ℝ} {C : ℕ}
    (hδ0 : 0 ≤ δ_err) (hδ90 : 90 * δ_err ≤ 1)
    (E₁ : Finset ((Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i))
    (hE₁_pos : 0 < ∑ p ∈ E₁, (otherPairPMF m μSEp μTEp i p).toReal)
    (hE₁_good : ∀ p ∈ E₁,
      (goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).Nonempty ∧
      ∀ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
        IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C (p.1 q) p.2)
    (hE₁_ep : ∑ p ∈ E₁, ((otherPairPMF m μSEp μTEp i p).toReal /
        (∑ p' ∈ E₁, (otherPairPMF m μSEp μTEp i p').toReal)) *
        ∑ sEp : Fin m → Fin (epochSize i) → (Fin k → Bool),
        ∑ ti : Fin (epochSize i) → (Fin k → Bool),
          (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
            (D.epochProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) i q : ℝ) ≤
        8 * t_tot / (g_i ^ 2 * (ℓ : ℝ)))
    (hE₁_tot : ∑ p ∈ E₁, ((otherPairPMF m μSEp μTEp i p).toReal /
        (∑ p' ∈ E₁, (otherPairPMF m μSEp μTEp i p').toReal)) *
        ∑ sEp : Fin m → Fin (epochSize i) → (Fin k → Bool),
        ∑ ti : Fin (epochSize i) → (Fin k → Bool),
          (PMF.pi (fun _ : Fin m => μSEp i) sEp).toReal * (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
            (D.totalProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q : ℝ) ≤
        4 * t_tot / g_i ^ 2) :
    let μO := otherPairPMF m μSEp μTEp i
    let μSE := PMF.pi fun _ : Fin m => μSEp i
    let probE₁ := ∑ p ∈ E₁, (μO p).toReal
    let E₂slice (p : (Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) :
        Finset (Fin m → Fin (epochSize i) → (Fin k → Bool)) :=
      Finset.univ.filter fun sEp =>
        (1 - 10 * δ_err) * ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
          ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)
    let probE₂Cond : ℝ := ∑ p ∈ E₁, ((μO p).toReal / probE₁) * ∑ sEp ∈ E₂slice p, (μSE sEp).toReal
    (∀ p ∈ E₁, (9 / 10 : ℝ) ≤ ∑ sEp ∈ E₂slice p, (μSE sEp).toReal) ∧
    (9 / 10 : ℝ) ≤ probE₂Cond ∧
    (∀ p ∈ E₁, ∀ sEp ∈ E₂slice p,
      (1 - 10 * δ_err) * ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
        ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ) ∧
      ∀ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
        IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C (p.1 q) p.2 ∧
        |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)| ≤ (1 - β) / (1 + β)) ∧
    (∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
        (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
        ∑ ti : Fin (epochSize i) → (Fin k → Bool), (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
            ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
            (D.epochProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) i q : ℝ) ≤
      10 * t_tot / (g_i ^ 2 * (ℓ : ℝ))) ∧
    (∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
        (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
        ∑ ti : Fin (epochSize i) → (Fin k → Bool), (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
            ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
            (D.totalProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q : ℝ) ≤
      5 * t_tot / g_i ^ 2) := by
  classical
  set μO := otherPairPMF m μSEp μTEp i
  set μSE := PMF.pi fun _ : Fin m => μSEp i
  set probE₁ := ∑ p ∈ E₁, (μO p).toReal
  set E₂slice : ((Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) →
      Finset (Fin m → Fin (epochSize i) → (Fin k → Bool)) := fun p =>
    Finset.univ.filter fun sEp =>
      (1 - 10 * δ_err) * ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
        ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)
  set probE₂Cond : ℝ := ∑ p ∈ E₁, ((μO p).toReal / probE₁) * ∑ sEp ∈ E₂slice p, (μSE sEp).toReal
  have hslice_910 : ∀ p ∈ E₁, (9 / 10 : ℝ) ≤ ∑ sEp ∈ E₂slice p, (μSE sEp).toReal := by
    intro p hp
    set Q₁ := goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2
    have hQ₁_ne : Q₁.Nonempty := (hE₁_good p hp).1
    have hQ₁_pos : (0 : ℝ) < Q₁.card := Nat.cast_pos.mpr hQ₁_ne.card_pos
    have hbad_q (q : Fin m) (hq : q ∈ Q₁) :
        ∑ sEp, (μSE sEp).toReal *
          (if (1 - β) / (1 + β) < |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)|
            then (1 : ℝ) else 0) ≤ δ_err := by
      have hbal := ((hE₁_good p hp).2 q hq).1
      rw [← PMF.pi_map_eval (fun _ : Fin m => μSEp i) q] at hbal
      refine le_trans ?_ hbal
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ x)
          (Set.indicator_le_self _ _ x))]
      have hterm (si : Fin (epochSize i) → (Fin k → Bool)) :
          (Set.indicator {si' | (1 - β) / (1 + β) <
              |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) si'|}
            (μSE.map fun sEp => sEp q) si).toReal =
          ∑ sEp, (μSE sEp).toReal *
            (if sEp q = si ∧ (1 - β) / (1 + β) <
                |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) si|
              then (1 : ℝ) else 0) := by
        by_cases hx : (1 - β) / (1 + β) < |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) si|
        · rw [Set.indicator_of_mem hx, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          refine Finset.sum_congr rfl fun sEp _ => ?_
          by_cases h : sEp q = si
          · simp [h, hx]
          · rw [ite_eq_right (fun he => h he.symm), ite_eq_right (fun he => h he.1),
              ENNReal.toReal_zero, mul_zero]
        · rw [Set.indicator_of_notMem hx, ENNReal.toReal_zero]
          symm; exact Finset.sum_eq_zero fun sEp _ => by simp [hx]
      change _ ≤ ∑ si, (Set.indicator {si' | (1 - β) / (1 + β) <
        |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) si'|}
        (μSE.map fun sEp => sEp q) si).toReal
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine le_of_eq (Finset.sum_congr rfl fun sEp _ => ?_)
      rw [Finset.sum_eq_single (sEp q)]
      · by_cases hx : (1 - β) / (1 +
        β) < |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)| <;>
          simp [hx]
      · intro si _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexp_bad :
        ∑ sEp, (μSE sEp).toReal *
          ((Q₁.card : ℝ) - ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)) ≤
        δ_err * (Q₁.card : ℝ) := by
      have hdiff_eq (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) :
          (Q₁.card : ℝ) - ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ) =
            ∑ q ∈ Q₁, if (1 - β) / (1 + β) <
                |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)|
              then (1 : ℝ) else 0 := by
        have hpart : (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card +
            (Q₁.filter fun q =>
              (1 - β) / (1 + β) < |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)|).card =
            Q₁.card := by
          have h1 := Finset.card_filter_add_card_filter_not (s := Q₁)
            (p := fun q => |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)| ≤
              (1 - β) / (1 + β))
          have hfilt :
              Q₁.filter (fun q => ¬ |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)| ≤
                (1 - β) / (1 + β)) =
              Q₁.filter (fun q => (1 - β) / (1 + β) <
                |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)|) := by
            ext q; simp [not_le]
          rw [hfilt] at h1
          simpa only [goodQuerySet2] using h1
        rw [Finset.sum_boole]
        have hpr : ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ) +
            ((Q₁.filter fun q =>
              (1 - β) / (1 +
                β) < |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)|).card : ℝ) =
            (Q₁.card : ℝ) := by exact_mod_cast hpart
        linarith
      simp_rw [hdiff_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ q ∈ Q₁, ∑ sEp, (μSE sEp).toReal *
              (if (1 - β) / (1 + β) < |meanSign (epochSlice f i (p.1 q) p.2) (μTEp i) (sEp q)|
                then (1 : ℝ) else 0)
          ≤ ∑ _q ∈ Q₁, δ_err := Finset.sum_le_sum fun q hq => hbad_q q hq
        _ = δ_err * (Q₁.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Markov on `sEp ∉ E₂slice p`: `Q₁.card - Q₂.card > 10 * δ_err * Q₁.card`.
    have hcompl_le : ∑ sEp ∈ (E₂slice p)ᶜ, (μSE sEp).toReal ≤ 1 / 10 := by
      by_cases hδz : δ_err = 0
      · subst hδz
        have hzero : ∑ sEp ∈ (E₂slice p)ᶜ, (μSE sEp).toReal = 0 := by
          refine Finset.sum_eq_zero fun sEp hsEp => ?_
          have hnot : (goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 sEp).card < Q₁.card := by
            have hnm := Finset.mem_compl.mp hsEp
            by_contra hge
            apply hnm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hge' : Q₁.card ≤ (goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 sEp).card :=
              not_lt.mp hge
            have : (Q₁.card : ℝ) ≤
                ((goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 sEp).card : ℝ) := by
              exact_mod_cast hge'
            linarith
          have hpos_diff : 0 < (Q₁.card : ℝ) -
              ((goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 sEp).card : ℝ) := by
            have : ((goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 sEp).card : ℝ) <
                (Q₁.card : ℝ) := by exact_mod_cast hnot
            linarith
          have hterm_le : (μSE sEp).toReal * ((Q₁.card : ℝ) -
              ((goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 sEp).card : ℝ)) ≤ 0 := by
            have h1 := Finset.single_le_sum (f := fun s => (μSE s).toReal *
              ((Q₁.card : ℝ) - ((goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 s).card : ℝ)))
              (fun s _ => mul_nonneg ENNReal.toReal_nonneg (by
                have : ((goodQuerySet2 f i (μSEp i) (μTEp i) β 0 C p.1 p.2 s).card : ℝ) ≤
                    (Q₁.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card
                    (goodQuerySet2_subset_goodQuerySet1 _ _ _ _ _ _ _ _ _ _)
                linarith))
              (Finset.mem_univ sEp)
            linarith
          nlinarith [ENNReal.toReal_nonneg (a := μSE sEp)]
        linarith
      · have hδ_pos : 0 < δ_err := lt_of_le_of_ne hδ0 (Ne.symm hδz)
        have hmarkov : (10 * δ_err * (Q₁.card : ℝ)) * (∑ sEp ∈ (E₂slice p)ᶜ, (μSE sEp).toReal) ≤
            δ_err * (Q₁.card : ℝ) := by
          rw [Finset.mul_sum]
          calc ∑ sEp ∈ (E₂slice p)ᶜ, (10 * δ_err * (Q₁.card : ℝ)) * (μSE sEp).toReal
              ≤ ∑ sEp ∈ (E₂slice p)ᶜ, (μSE sEp).toReal *
                  ((Q₁.card : ℝ) -
                    ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)) := by
                refine Finset.sum_le_sum fun sEp hsEp => ?_
                have hnot : ¬ (1 - 10 * δ_err) * (Q₁.card : ℝ) ≤
                    ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ) := by
                  intro hge
                  exact (Finset.mem_compl.mp hsEp) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
            _ ≤ ∑ sEp, (μSE sEp).toReal *
                  ((Q₁.card : ℝ) -
                    ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ =>
                  mul_nonneg ENNReal.toReal_nonneg (by
                    have : ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 s).card : ℝ) ≤
                        (Q₁.card : ℝ) := by
                      exact_mod_cast Finset.card_le_card
                        (goodQuerySet2_subset_goodQuerySet1 _ _ _ _ _ _ _ _ _ _)
                    linarith)
            _ ≤ δ_err * (Q₁.card : ℝ) := hexp_bad
        nlinarith [mul_pos hδ_pos hQ₁_pos]
    have hsum1 : (∑ sEp ∈ E₂slice p, (μSE sEp).toReal) +
        (∑ sEp ∈ (E₂slice p)ᶜ, (μSE sEp).toReal) = 1 := by
      rw [Finset.sum_add_sum_compl, sum_toReal]
    linarith
  have hprobE₂ : (9 / 10 : ℝ) ≤ probE₂Cond := by
    calc (9 / 10 : ℝ) = ∑ p ∈ E₁, ((μO p).toReal / probE₁) * (9 / 10 : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_div, div_self hE₁_pos.ne', one_mul]
      _ ≤ probE₂Cond := Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (hslice_910 p hp) (div_nonneg ENNReal.toReal_nonneg hE₁_pos.le)
  have hprobE₂_pos : 0 < probE₂Cond := by linarith
  -- Conditioning multiplier `(5 / 4)` from `1 / (9 / 10) * 1 / (1 - 10 * δ_err) ≤ 5 / 4`.
  have hcond_le (F : (Fin m → EpochInput epochSize k) → EpochInput epochSize k → Fin m → ℝ)
      (hF_nn : ∀ Svec T q, 0 ≤ F Svec T q) :
      ∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
        (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
        ∑ ti, (μTEp i ti).toReal *
          ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
            ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
            F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q ≤
      (5 / 4 : ℝ) *
        ∑ p ∈ E₁, ((μO p).toReal / probE₁) *
          ∑ sEp, ∑ ti, (μSE sEp).toReal * (μTEp i ti).toReal *
            ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
              ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q := by
    have hfac : (probE₂Cond * (1 - 10 * δ_err))⁻¹ ≤ 5 / 4 := by
      have h1 : (4 / 5 : ℝ) ≤ probE₂Cond * (1 - 10 * δ_err) := by nlinarith
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hQ₁_pos : (0 : ℝ) < (goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card :=
      Nat.cast_pos.mpr (hE₁_good p hp).1.card_pos
    have hinner :
        ∑ sEp ∈ E₂slice p,
          (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
          ∑ ti, (μTEp i ti).toReal *
            ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
              ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q ≤
        (5 / 4 : ℝ) * (((μO p).toReal / probE₁) *
          ∑ sEp, ∑ ti, (μSE sEp).toReal * (μTEp i ti).toReal *
            ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
              ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine (Finset.sum_le_sum fun sEp hsEp => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun sEp _ _ => by
          refine mul_nonneg
            (mul_nonneg (by norm_num) (div_nonneg ENNReal.toReal_nonneg hE₁_pos.le)) ?_
          exact Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hF_nn _ _ _)))
      have hcard2_ge : (1 - 10 * δ_err) *
          ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
          ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ) :=
        (Finset.mem_filter.mp hsEp).2
      have hcard2_pos : 0 < ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)
        :=
        lt_of_lt_of_le (mul_pos (by linarith) hQ₁_pos) hcard2_ge
      have hinv_comb :
          (probE₂Cond * ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ))⁻¹ ≤
          (5 / 4 : ℝ) * ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ := by
        have h1 : probE₂Cond * (1 - 10 * δ_err) *
            ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
            probE₂Cond * ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)
              := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hcard2_ge hprobE₂_pos.le
        have h2 :
            (probE₂Cond *
              ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ))⁻¹ ≤
            (probE₂Cond * (1 - 10 * δ_err))⁻¹ *
              ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ := by
          rw [← mul_inv]
          exact inv_anti₀ (mul_pos (mul_pos hprobE₂_pos (by linarith)) hQ₁_pos) h1
        exact h2.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ti _ => ?_
      have hsub_le :
          ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
            (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
              ((μTEp i ti).toReal *
                (((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
                  F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q)) ≤
          ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
            (5 / 4 : ℝ) * ((μO p).toReal / probE₁) *
              ((μSE sEp).toReal * (μTEp i ti).toReal *
                (((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
                  F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q)) := by
        refine (Finset.sum_le_sum fun q _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (goodQuerySet2_subset_goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp)
            fun q _ _ =>
              mul_nonneg (mul_nonneg (by norm_num) (div_nonneg ENNReal.toReal_nonneg hE₁_pos.le))
                (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hF_nn _ _ _))))
        have hreL : (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
              ((μTEp i ti).toReal *
                (((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
                  F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q)) =
            ((μO p).toReal / probE₁) * (μSE sEp).toReal * (μTEp i ti).toReal *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q *
              (probE₂Cond *
                ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ))⁻¹ := by
          rw [mul_inv]; ring
        have hreR : (5 / 4 : ℝ) * ((μO p).toReal / probE₁) *
              ((μSE sEp).toReal * (μTEp i ti).toReal *
                (((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
                  F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q)) =
            ((μO p).toReal / probE₁) * (μSE sEp).toReal * (μTEp i ti).toReal *
              F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q *
              ((5 / 4 : ℝ) * ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹)
                := by
          ring
        rw [hreL, hreR]
        exact mul_le_mul_of_nonneg_left hinv_comb
          (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg ENNReal.toReal_nonneg hE₁_pos.le)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (hF_nn _ _ _))
      calc (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
            ((μTEp i ti).toReal *
              ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
                ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
                  F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q)
          = ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
              (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) *
                ((μTEp i ti).toReal *
                  (((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
                    F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
              (5 / 4 : ℝ) * ((μO p).toReal / probE₁) *
                ((μSE sEp).toReal * (μTEp i ti).toReal *
                  (((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
                    F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q)) := hsub_le
        _ = (5 / 4 : ℝ) * ((μO p).toReal / probE₁) *
              ((μSE sEp).toReal * (μTEp i ti).toReal *
                ∑ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
                  ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)⁻¹ *
                    F (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q) := by
            rw [Finset.mul_sum, Finset.mul_sum]
    exact hinner
  refine ⟨hslice_910, hprobE₂, ?_, ?_, ?_⟩
  · intro p hp sEp hsEp
    refine ⟨(Finset.mem_filter.mp hsEp).2, fun q hq => ?_⟩
    obtain ⟨hq1, hqbal⟩ := Finset.mem_filter.mp hq
    exact ⟨(hE₁_good p hp).2 q hq1, hqbal⟩
  · have h1 := hcond_le (fun Svec T q => (D.epochProbes Svec T i q : ℝ))
      (fun _ _ _ => Nat.cast_nonneg _)
    calc _ ≤ (5 / 4 : ℝ) * (8 * t_tot / (g_i ^ 2 * (ℓ : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left hE₁_ep (by norm_num))
      _ = 10 * t_tot / (g_i ^ 2 * (ℓ : ℝ)) := by ring
  · have h1 := hcond_le (fun Svec T q => (D.totalProbes Svec T q : ℝ))
      (fun _ _ _ => Nat.cast_nonneg _)
    calc _ ≤ (5 / 4 : ℝ) * (4 * t_tot / g_i ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left hE₁_tot (by norm_num))
      _ = 5 * t_tot / g_i ^ 2 := by ring

/-! ### Main Dynamic-to-One-Way Simulation Theorem (`thm:simulation`, `main.tex:590-601`) -/

/-- **Theorem (`thm:simulation`, `main.tex:590-601, 686-702`)**:
Given a dynamic chronogram cell-probe data structure `D` solving `f` with worst-case update time
`t_u`, average query time `≤ t_tot`, and hardness `(g_i, β, δ_err, C_hard)` on all epochs in
`[ℓ/3, 5ℓ/6]` (`ℓ ≥ 6`, `90 * δ_err ≤ 1`), for any sampling parameter `p ∈ (0, 1 / 2]` there exist:
- an epoch `i ∈ [ℓ/3, 5ℓ/6]`,
- a fixed `(Svec⁻ⁱ, T₋ᵢ)` in the first-stage good event `E₁` (with `Pr[E₁] ≥ g_i / 2`,
  `|𝒬ᵢ| ≥ g_i m / 2`, and every `q ∈ 𝒬ᵢ` satisfying `IsGoodSlice`),
- the second-stage good event `E₂ ⊆ Svecⁱ` with `Pr[E₂] ≥ 9 / 10` (every `sEp ∈ E₂` has
  `|𝒬'ᵢ| ≥ (1 - 10 δ_err) |𝒬ᵢ|`), and
- a `C_msg`-bit one-way communication message family `M(sEp, t_i)` (with
  `C_msg = lyMsgBits cells w (⌊8 p S⌋ + S_cac)` where `S = t_u * epochSize i` and
  `S_cac = t_u * ∑_{j < i} epochSize j`)
achieving conditional advantage over `sEp | E₂`, `q ~ Unif(𝒬'ᵢ)`, `t_i ~ μTEp i` at least
`(1 / 2) * (exp(-3000 * (...)) - exp(-6 * p * S))`! -/
theorem thm_simulation {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k cells w tu : ℕ}
    (hm : 0 < m) (hℓ : 6 ≤ ℓ)
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (μSEp μTEp : ∀ j : Fin ℓ, PMF (Fin (epochSize j) → (Fin k → Bool)))
    (D : DynamicGMPDS m epochSize k cells w)
    (hsolves : D.Solves f) (htu : D.HasUpdateTime tu)
    {t_tot g_i β δ_err p : ℝ} (C_hard : Fin ℓ → ℕ)
    (ht_tot_nn : 0 ≤ t_tot) (hg0 : 0 < g_i) (hg1 : g_i ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ0 : 0 ≤ δ_err) (hδ90 : 90 * δ_err ≤ 1)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (havg : ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ Svec, ∑ T, (PMF.pi (fun _ : Fin m => PMF.pi μSEp) Svec).toReal *
          (PMF.pi μTEp T).toReal * (D.totalProbes Svec T q : ℝ) ≤ t_tot)
    (hhard : ∀ i : Fin ℓ, ℓ / 3 ≤ i.1 → i.1 ≤ 5 * ℓ / 6 →
      IsHardAtEpoch f i (μSEp i) (μTEp i) (otherEpochsPMF μSEp i) (otherEpochsPMF μTEp i)
        g_i β δ_err (C_hard i)) :
    ∃ (i : Fin ℓ) (_ : ℓ / 3 ≤ i.1 ∧ i.1 ≤ 5 * ℓ / 6)
      (sO : Fin m → OtherEpochs epochSize k i) (tO : OtherEpochs epochSize k i),
      let C := C_hard i
      let Q₁ := goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C sO tO
      let μSE := PMF.pi fun _ : Fin m => μSEp i
      let E₂ : Finset (Fin m → Fin (epochSize i) → (Fin k → Bool)) :=
        Finset.univ.filter fun sEp =>
          (1 - 10 * δ_err) * (Q₁.card : ℝ) ≤
            ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).card : ℝ)
      let probE₂ := ∑ sEp ∈ E₂, (μSE sEp).toReal
      let S := tu * epochSize i
      let S_cac := tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j
      let C_msg := lyMsgBits cells w (Nat.floor (8 * p * (S : ℝ)) + S_cac)
      let t_tot' := 30 * t_tot / g_i ^ 2
      let t_q' := 60 * t_tot / (g_i ^ 2 * (ℓ : ℝ))
      g_i * (m : ℝ) / 2 ≤ (Q₁.card : ℝ) ∧
      (∀ q ∈ Q₁, IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C (sO q) tO) ∧
      (9 / 10 : ℝ) ≤ probE₂ ∧
      ∃ (M : (Fin m → Fin (epochSize i) → (Fin k → Bool)) →
          (Fin (epochSize i) → (Fin k → Bool)) → Fin (2 ^ C_msg)),
        (1 / 2 : ℝ) *
          (Real.exp (-((3000 : ℝ) *
            (Real.log p⁻¹ *
              ((t_q' + 1) +
                Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
              Real.log β⁻¹ + 3))) -
            Real.exp (-(6 * p * (S : ℝ)))) ≤
        ∑ sEp ∈ E₂, ((μSE sEp).toReal / probE₂) *
          (if hne : (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).Nonempty then
            oneWayProtocolAdv
              (fun q : {q : Fin m // q ∈ goodQuerySet2 f i (μSEp i)
                (μTEp i) β δ_err C sO tO sEp} =>
                normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1))
              (unifFinsetPMF _ hne) (μTEp i) (M sEp)
          else 0) := by
  classical
  -- Step 1: Apply `cl_good_event_minus_i` and `cl_good_event`.
  obtain ⟨i, hi_range, hprobE₁, hE₁_good_raw, hE₁_ep, hE₁_tot⟩ :=
    cl_good_event_minus_i hm hℓ f μSEp μTEp D C_hard ht_tot_nn hg0 hg1 havg hhard
  set C := C_hard i
  set E₁ : Finset ((Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) :=
    Finset.univ.filter fun p =>
      g_i * (m : ℝ) / 2 ≤ ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ)
  set μO := otherPairPMF m μSEp μTEp i
  set μSE := PMF.pi fun _ : Fin m => μSEp i
  set probE₁ := ∑ p ∈ E₁, (μO p).toReal
  have hprobE₁_pos : 0 < probE₁ := lt_of_lt_of_le (by positivity) hprobE₁
  have hE₁_good : ∀ p ∈ E₁,
      (goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).Nonempty ∧
      ∀ q ∈ goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2,
        IsGoodSlice f i (μSEp i) (μTEp i) β δ_err C (p.1 q) p.2 := by
    intro p hp
    obtain ⟨hcard, hgs⟩ := hE₁_good_raw p hp
    have hpos : 0 < (goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have : (0 : ℝ) < (goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card :=
        lt_of_lt_of_le (by positivity) hcard
      exact_mod_cast this
    exact ⟨Finset.card_pos.mp hpos, hgs⟩
  obtain ⟨hslice_910, hprobE₂, hE₂_good, hE₂_ep, hE₂_tot⟩ :=
    cl_good_event i f μSEp μTEp D hδ0 hδ90 E₁ hprobE₁_pos hE₁_good hE₁_ep hE₁_tot
  set E₂slice : ((Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i) →
      Finset (Fin m → Fin (epochSize i) → (Fin k → Bool)) := fun p =>
    Finset.univ.filter fun sEp =>
      (1 - 10 * δ_err) * ((goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2).card : ℝ) ≤
        ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)
  set probE₂Cond : ℝ := ∑ p ∈ E₁, ((μO p).toReal / probE₁) * ∑ sEp ∈ E₂slice p, (μSE sEp).toReal
  -- Step 2: Pick a single good `(sO, tO) ∈ E₁` whose conditional normalized probe score is `≤ 2`.
  set A_tot : ℝ := 5 * t_tot / g_i ^ 2
  set A_q : ℝ := 10 * t_tot / (g_i ^ 2 * (ℓ : ℝ))
  let totOf (p : (Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i)
      (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) : ℝ :=
    ∑ ti : Fin (epochSize i) → (Fin k → Bool), (μTEp i ti).toReal *
      ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
        ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
        (D.totalProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) q : ℝ)
  let epOf (p : (Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i)
      (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) : ℝ :=
    ∑ ti : Fin (epochSize i) → (Fin k → Bool), (μTEp i ti).toReal *
      ∑ q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp,
        ((goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C p.1 p.2 sEp).card : ℝ)⁻¹ *
        (D.epochProbes (mergeSvec i sEp p.1) (mergeEpoch i ti p.2) i q : ℝ)
  let score (p : (Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i)
      (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) : ℝ :=
    if t_tot = 0 then (if totOf p sEp = 0 ∧ epOf p sEp = 0 then 0 else 100)
    else totOf p sEp / A_tot + epOf p sEp / A_q
  have hscore_nn (p : (Fin m → OtherEpochs epochSize k i) × OtherEpochs epochSize k i)
      (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) : 0 ≤ score p sEp := by
    have ht_nn : 0 ≤ totOf p sEp := Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    have he_nn : 0 ≤ epOf p sEp := Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    dsimp only [score]; split_ifs with ht0 h00
    · exact le_rfl
    · norm_num
    · have ht_pos : 0 < t_tot := lt_of_le_of_ne ht_tot_nn (Ne.symm ht0)
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      exact add_nonneg (div_nonneg ht_nn (by positivity)) (div_nonneg he_nn (by positivity))
  have hscore_avg :
      ∑ p ∈ E₁, ((μO p).toReal / probE₁) *
        ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / probE₂Cond) * score p sEp ≤ 2 := by
    have hrew (F : _ → _ → ℝ) :
        ∑ p ∈ E₁, ((μO p).toReal / probE₁) *
          ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / probE₂Cond) * F p sEp =
        ∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
          (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * F p sEp := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sEp _ => by ring
    by_cases ht0 : t_tot = 0
    · have hA_tot0 : A_tot = 0 := by dsimp only [A_tot]; rw [ht0]; simp
      have hA_q0 : A_q = 0 := by dsimp only [A_q]; rw [ht0]; simp
      have h1 : ∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
          (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * totOf p sEp ≤ 0 :=
        hA_tot0 ▸ hE₂_tot
      have h2 : ∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
          (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * epOf p sEp ≤ 0 :=
        hA_q0 ▸ hE₂_ep
      have htot_nn_all (p' : _) (s' : _) : 0 ≤ totOf p' s' :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      have hep_nn_all (p' : _) (s' : _) : 0 ≤ epOf p' s' :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      have hwt_nn_all (p' : _) (s' : _) :
          0 ≤ ((μO p').toReal / probE₁) * (μSE s').toReal / probE₂Cond :=
        div_nonneg (mul_nonneg (div_nonneg ENNReal.toReal_nonneg hprobE₁_pos.le)
          ENNReal.toReal_nonneg) (by linarith)
      have hzero : ∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
          (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * score p sEp = 0 := by
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun sEp hsEp => ?_
        set wt := ((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond
        have hwt_nn : 0 ≤ wt := hwt_nn_all p sEp
        by_cases hwt0 : wt = 0
        · rw [hwt0, zero_mul]
        · have hwt_pos : 0 < wt := lt_of_le_of_ne hwt_nn (Ne.symm hwt0)
          have hle1 : wt * totOf p sEp ≤ 0 :=
            (Finset.single_le_sum (f := fun s' =>
              (((μO p).toReal / probE₁) * (μSE s').toReal / probE₂Cond) * totOf p s')
              (fun s' _ => mul_nonneg (hwt_nn_all p s') (htot_nn_all p s')) hsEp).trans
              ((Finset.single_le_sum (f := fun p' => ∑ s' ∈ E₂slice p',
                (((μO p').toReal / probE₁) * (μSE s').toReal / probE₂Cond) * totOf p' s')
                (fun p' _ => Finset.sum_nonneg fun s' _ =>
                  mul_nonneg (hwt_nn_all p' s') (htot_nn_all p' s')) hp).trans h1)
          have hle2 : wt * epOf p sEp ≤ 0 :=
            (Finset.single_le_sum (f := fun s' =>
              (((μO p).toReal / probE₁) * (μSE s').toReal / probE₂Cond) * epOf p s')
              (fun s' _ => mul_nonneg (hwt_nn_all p s') (hep_nn_all p s')) hsEp).trans
              ((Finset.single_le_sum (f := fun p' => ∑ s' ∈ E₂slice p',
                (((μO p').toReal / probE₁) * (μSE s').toReal / probE₂Cond) * epOf p' s')
                (fun p' _ => Finset.sum_nonneg fun s' _ =>
                  mul_nonneg (hwt_nn_all p' s') (hep_nn_all p' s')) hp).trans h2)
          have htot0 : totOf p sEp = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_right hle1 hwt_pos) (htot_nn_all p sEp)
          have hep0 : epOf p sEp = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_right hle2 hwt_pos) (hep_nn_all p sEp)
          dsimp only [score]
          rw [ite_eq_left ht0, ite_eq_left ⟨htot0, hep0⟩, mul_zero]
      rw [hrew score, hzero]; norm_num
    · have ht_pos : 0 < t_tot := lt_of_le_of_ne ht_tot_nn (Ne.symm ht0)
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      have hAt_pos : 0 < A_tot := by dsimp only [A_tot]; positivity
      have hAq_pos : 0 < A_q := by dsimp only [A_q]; positivity
      have hsum : ∑ p ∈ E₁, ((μO p).toReal / probE₁) *
            ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / probE₂Cond) * score p sEp =
          (∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
            (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * totOf p sEp) / A_tot +
          (∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
            (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * epOf p sEp) / A_q := by
        rw [hrew score, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun sEp _ => by simp [score, ht0, mul_add, mul_div_assoc]
      rw [hsum]
      have h1 : (∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
          (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * totOf p sEp) / A_tot ≤ 1 :=
        (div_le_one hAt_pos).mpr hE₂_tot
      have h2 : (∑ p ∈ E₁, ∑ sEp ∈ E₂slice p,
          (((μO p).toReal / probE₁) * (μSE sEp).toReal / probE₂Cond) * epOf p sEp) / A_q ≤ 1 :=
        (div_le_one hAq_pos).mpr hE₂_ep
      linarith
  have hex_p : ∃ p ∈ E₁,
      ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / ∑ s' ∈ E₂slice p, (μSE s').toReal) * score p sEp ≤
        3 := by
    by_contra hall
    push Not at hall
    have hprobE₂_le1 : probE₂Cond ≤ 1 := by
      calc probE₂Cond ≤ ∑ p ∈ E₁, ((μO p).toReal / probE₁) * 1 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal _))
              (div_nonneg ENNReal.toReal_nonneg hprobE₁_pos.le)
        _ = 1 := by simp only [mul_one]; rw [← Finset.sum_div, div_self hprobE₁_pos.ne']
    have hgt : (27 / 10 : ℝ) <
        ∑ p ∈ E₁, ((μO p).toReal / probE₁) *
          ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / probE₂Cond) * score p sEp := by
      have hE₁_ne : E₁.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [probE₁, hemp] at hprobE₁_pos
      have hterm (p : _) (hp : p ∈ E₁) :
          (27 / 10 : ℝ) * ((μO p).toReal / probE₁) ≤
            ((μO p).toReal / probE₁) *
              ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / probE₂Cond) * score p sEp := by
        have hp_ge : (9 / 10 : ℝ) ≤ ∑ s' ∈ E₂slice p, (μSE s').toReal := hslice_910 p hp
        have hgt_p := hall p hp
        have hscale : ∑ sEp ∈ E₂slice p, (μSE sEp).toReal * score p sEp >
            3 * ∑ s' ∈ E₂slice p, (μSE s').toReal := by
          have h1 : (∑ sEp ∈ E₂slice p, (μSE sEp).toReal * score p sEp) /
              (∑ s' ∈ E₂slice p, (μSE s').toReal) =
              ∑ sEp ∈ E₂slice p,
                ((μSE sEp).toReal / ∑ s' ∈ E₂slice p, (μSE s').toReal) * score p sEp := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun sEp _ => by ring
          rw [← h1, lt_div_iff₀ (by linarith)] at hgt_p
          exact hgt_p
        have hdiv_ge : (27 / 10 : ℝ) ≤
            ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / probE₂Cond) * score p sEp := by
          have h1 : (∑ sEp ∈ E₂slice p, (μSE sEp).toReal * score p sEp) / probE₂Cond =
              ∑ sEp ∈ E₂slice p, ((μSE sEp).toReal / probE₂Cond) * score p sEp := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun sEp _ => by ring
          rw [← h1, le_div_iff₀ (by linarith)]
          nlinarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hdiv_ge (div_nonneg ENNReal.toReal_nonneg hprobE₁_pos.le)
      have hstrict : ∃ p ∈ E₁, 0 < (μO p).toReal := by
        by_contra h0
        push Not at h0
        have : probE₁ = 0 := Finset.sum_eq_zero fun p hp =>
          le_antisymm (h0 p hp) ENNReal.toReal_nonneg
        linarith
      obtain ⟨p₀, hp₀, hp₀_pos⟩ := hstrict
      have hterm_strict : (27 / 10 : ℝ) * ((μO p₀).toReal / probE₁) <
          ((μO p₀).toReal / probE₁) *
            ∑ sEp ∈ E₂slice p₀, ((μSE sEp).toReal / probE₂Cond) * score p₀ sEp := by
        have hp_ge : (9 / 10 : ℝ) ≤ ∑ s' ∈ E₂slice p₀, (μSE s').toReal := hslice_910 p₀ hp₀
        have hgt_p := hall p₀ hp₀
        have hscale : 3 * ∑ s' ∈ E₂slice p₀, (μSE s').toReal <
            ∑ sEp ∈ E₂slice p₀, (μSE sEp).toReal * score p₀ sEp := by
          have h1 : (∑ sEp ∈ E₂slice p₀, (μSE sEp).toReal * score p₀ sEp) /
              (∑ s' ∈ E₂slice p₀, (μSE s').toReal) =
              ∑ sEp ∈ E₂slice p₀,
                ((μSE sEp).toReal / ∑ s' ∈ E₂slice p₀, (μSE s').toReal) * score p₀ sEp := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun sEp _ => by ring
          rw [← h1, lt_div_iff₀ (by linarith)] at hgt_p; exact hgt_p
        have hdiv_gt : (27 / 10 : ℝ) <
            ∑ sEp ∈ E₂slice p₀, ((μSE sEp).toReal / probE₂Cond) * score p₀ sEp := by
          have h1 : (∑ sEp ∈ E₂slice p₀, (μSE sEp).toReal * score p₀ sEp) / probE₂Cond =
              ∑ sEp ∈ E₂slice p₀, ((μSE sEp).toReal / probE₂Cond) * score p₀ sEp := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun sEp _ => by ring
          rw [← h1, lt_div_iff₀ (by linarith)]
          nlinarith
        rw [mul_comm]
        exact mul_lt_mul_of_pos_left hdiv_gt (div_pos hp₀_pos hprobE₁_pos)
      calc (27 / 10 : ℝ) = ∑ p ∈ E₁, (27 / 10 : ℝ) * ((μO p).toReal / probE₁) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, div_self hprobE₁_pos.ne', mul_one]
        _ < _ := Finset.sum_lt_sum hterm ⟨p₀, hp₀, hterm_strict⟩
    linarith
  obtain ⟨⟨sO, tO⟩, hp_mem, hp_score⟩ := hex_p
  refine ⟨i, hi_range, sO, tO, ?_⟩
  set Q₁ := goodQuerySet1 f i (μSEp i) (μTEp i) β δ_err C sO tO
  set E₂ := E₂slice (sO, tO)
  set probE₂ := ∑ sEp ∈ E₂, (μSE sEp).toReal
  set S := tu * epochSize i
  set S_cac := tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j
  set C_msg := lyMsgBits cells w (Nat.floor (8 * p * (S : ℝ)) + S_cac)
  set t_tot' := 30 * t_tot / g_i ^ 2
  set t_q' := 60 * t_tot / (g_i ^ 2 * (ℓ : ℝ))
  have hprobE₂_ge : (9 / 10 : ℝ) ≤ probE₂ := hslice_910 (sO, tO) hp_mem
  have hprobE₂_pos : 0 < probE₂ := by linarith
  refine ⟨(hE₁_good_raw (sO, tO) hp_mem).1, (hE₁_good_raw (sO, tO) hp_mem).2, hprobE₂_ge, ?_⟩
  -- Step 3: For each `sEp ∈ E₂`, choose optimal `C_msg`-bit message `M sEp` attaining
  -- `oneWayDiscBound`.
  have hQ₂_ne (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) (hsEp : sEp ∈ E₂) :
      (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).Nonempty := by
    have h1 := (hE₂_good (sO, tO) hp_mem sEp hsEp).1
    have hQ₁_pos : (0 : ℝ) < Q₁.card := Nat.cast_pos.mpr (hE₁_good (sO, tO) hp_mem).1.card_pos
    have hpos : (0 : ℝ) < (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).card :=
      lt_of_lt_of_le (mul_pos (by linarith) hQ₁_pos) h1
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  -- For any finite message space, `oneWayDiscBound` is attained by an explicit `M*`.
  let chooseM (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) :
      (Fin (epochSize i) → (Fin k → Bool)) → Fin (2 ^ C_msg) :=
    if hne : (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).Nonempty then
      let Ψ := fun q :
          {q : Fin m // q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp} =>
        normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1)
      let μQ := unifFinsetPMF _ hne
      (Finset.exists_max_image (Finset.univ : Finset ((Fin (epochSize i) → (Fin k → Bool)) →
        Fin (2 ^ C_msg)))
        (fun M => oneWayProtocolAdv Ψ μQ (μTEp i) M) Finset.univ_nonempty).choose
    else fun _ => ⟨0, Nat.two_pow_pos _⟩
  refine ⟨chooseM, ?_⟩
  have hchooseM_eq (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool))
      (hne : (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).Nonempty) :
      let Ψ := fun q :
          {q : Fin m // q ∈ goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp} =>
        normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1)
      oneWayProtocolAdv Ψ (unifFinsetPMF _ hne) (μTEp i) (chooseM sEp) =
        oneWayDiscBound Ψ (unifFinsetPMF _ hne) (μTEp i) C_msg := by
    intro Ψ
    dsimp only [chooseM]
    rw [dite_eq_left hne]
    set hmax := Finset.exists_max_image
      (Finset.univ : Finset ((Fin (epochSize i) → (Fin k → Bool)) → Fin (2 ^ C_msg)))
      (fun M => oneWayProtocolAdv Ψ (unifFinsetPMF _ hne) (μTEp i) M) Finset.univ_nonempty
    apply le_antisymm
    · exact le_ciSup (Finite.bddAbove_range _) hmax.choose
    · exact ciSup_le fun M => hmax.choose_spec.2 M (Finset.mem_univ M)
  -- Step 4: On the Markov-fast subset `E₂fast := {sEp ∈ E₂ | score (sO, tO) sEp ≤ 6}`,
  -- `Pr[E₂fast | E₂] ≥ 1 / 2` and `thm_ly_simulation` applies with `(t_tot', t_q')`!
  let E₂fast := E₂.filter fun sEp => score (sO, tO) sEp ≤ 6
  have hfast_half : (1 / 2 : ℝ) ≤ ∑ sEp ∈ E₂fast, (μSE sEp).toReal / probE₂ := by
    have hbad : ∑ sEp ∈ E₂ \ E₂fast, (μSE sEp).toReal / probE₂ ≤ 1 / 2 := by
      have h6 : 6 * ∑ sEp ∈ E₂ \ E₂fast, (μSE sEp).toReal / probE₂ ≤ 3 := by
        rw [Finset.mul_sum]
        calc ∑ sEp ∈ E₂ \ E₂fast, 6 * ((μSE sEp).toReal / probE₂)
            ≤ ∑ sEp ∈ E₂ \ E₂fast, ((μSE sEp).toReal / probE₂) * score (sO, tO) sEp := by
              refine Finset.sum_le_sum fun sEp hsEp => ?_
              have hgt : 6 < score (sO, tO) sEp := by
                have hmem := Finset.mem_sdiff.mp hsEp
                by_contra hle
                exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, not_lt.mp hle⟩)
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hgt.le
                (div_nonneg ENNReal.toReal_nonneg hprobE₂_pos.le)
          _ ≤ ∑ sEp ∈ E₂, ((μSE sEp).toReal / probE₂) * score (sO, tO) sEp :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun sEp _ _ =>
                mul_nonneg (div_nonneg ENNReal.toReal_nonneg hprobE₂_pos.le) (hscore_nn _ _)
          _ ≤ 3 := hp_score
      linarith
    have htot : (∑ sEp ∈ E₂fast, (μSE sEp).toReal / probE₂) +
        (∑ sEp ∈ E₂ \ E₂fast, (μSE sEp).toReal / probE₂) = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ E₂), ← Finset.sum_div,
        div_self hprobE₂_pos.ne']
    linarith
  set LB : ℝ := Real.exp (-((3000 : ℝ) *
    (Real.log p⁻¹ *
      ((t_q' + 1) +
        Real.sqrt ((t_tot' + 1) * ((t_q' + 1) * Real.log p⁻¹ + Real.log β⁻¹ + 3))) +
      Real.log β⁻¹ + 3))) -
    Real.exp (-(6 * p * (S : ℝ)))
  -- On every `sEp ∈ E₂fast`, `thm_ly_simulation` gives `adv(sEp) ≥ LB`!
  have hfast_lb (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) (hsEp : sEp ∈ E₂fast) :
      LB ≤ if hne : (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).Nonempty then
        oneWayProtocolAdv
          (fun q : {q : Fin m // q ∈ goodQuerySet2 f i (μSEp i)
            (μTEp i) β δ_err C sO tO sEp} =>
            normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1))
          (unifFinsetPMF _ hne) (μTEp i) (chooseM sEp)
      else 0 := by
    have hsEp2 : sEp ∈ E₂ := (Finset.mem_filter.mp hsEp).1
    have hsc6 : score (sO, tO) sEp ≤ 6 := (Finset.mem_filter.mp hsEp).2
    have hne := hQ₂_ne sEp hsEp2
    rw [dite_eq_left hne, hchooseM_eq sEp hne]
    set Q₂ := goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp
    let defaultTi : Fin (epochSize i) → (Fin k → Bool) := fun _ _ => false
    let Dstat := D.toStaticCacheDS (mergeSvec i sEp sO) i tO Q₂ defaultTi
    have : Nonempty {q : Fin m // q ∈ Q₂} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    have hsol_stat : Dstat.Solves (fun q ti => epochSlice f i (sO q.1) tO (sEp q.1) ti) := by
      intro q ti
      dsimp only [Dstat]
      rw [DynamicGMPDS.toStaticCacheDS_query, DynamicGMPDS.toStaticCacheDS_finalMem,
        epochSlice_apply]
      exact hsolves (mergeSvec i sEp sO) (mergeEpoch i ti tO) q.1
    have hP_bd (q : {q : Fin m // q ∈ Q₂}) (ti : Fin (epochSize i) → (Fin k → Bool)) :
        |normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1) ti| ≤ 1 :=
      abs_normalizedRow_le_one _ _ _ _
    have hP_ge (q : {q : Fin m // q ∈ Q₂}) (ti : Fin (epochSize i) → (Fin k → Bool)) :
        β ≤ boolSign (epochSlice f i (sO q.1) tO (sEp q.1) ti) *
          normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1) ti := by
      rw [boolSign_mul_normalizedRow_eq_abs]
      have hbal := ((hE₂_good (sO, tO) hp_mem sEp hsEp2).2 q.1 q.2).2
      exact (abs_meanSign_le_iff_abs_normalizedRow_ge _ _ _ hβ0 hβ1).mp hbal ti
    have hS_stat : ∀ ti, (Dstat.updatedCells ti).card ≤ S := fun ti =>
      D.card_updatedCells_toStaticCacheDS_le htu (mergeSvec i sEp sO) i tO Q₂ defaultTi ti
    have hScac_stat : ∀ ti, (Dstat.cacheCells ti).card ≤ S_cac := fun ti =>
      D.card_cacheCells_toStaticCacheDS_le htu (mergeSvec i sEp sO) i tO Q₂ defaultTi ti
    have htot_eq : Dstat.expectedTotalProbes (unifFinsetPMF Q₂ hne) (μTEp i) =
      totOf (sO, tO) sEp := by
      rw [StaticCacheDS.expectedTotalProbes_eq_sum]
      simp only [Dstat, DynamicGMPDS.toStaticCacheDS_query, DynamicGMPDS.toStaticCacheDS_finalMem,
        totOf, DynamicGMPDS.totalProbes_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ti _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort Q₂]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [unifFinsetPMF_toReal]; ring
    have hep_eq : Dstat.expectedUpdatedProbes (unifFinsetPMF Q₂ hne) (μTEp i) =
      epOf (sO, tO) sEp := by
      rw [StaticCacheDS.expectedUpdatedProbes_eq_sum]
      simp only [StaticCacheDS.updatedProbes_eq_card, Dstat, DynamicGMPDS.toStaticCacheDS_query,
        DynamicGMPDS.toStaticCacheDS_finalMem, DynamicGMPDS.toStaticCacheDS_updatedCells,
        DynamicGMPDS.epochProbes_eq, epOf]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ti _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort Q₂]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [unifFinsetPMF_toReal]; ring
    have htot_le : totOf (sO, tO) sEp ≤ t_tot' := by
      have ht_nn : 0 ≤ totOf (sO, tO) sEp := Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      have he_nn : 0 ≤ epOf (sO, tO) sEp := Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      by_cases ht0 : t_tot = 0
      · dsimp only [score] at hsc6
        rw [ite_eq_left ht0] at hsc6
        have h00 : totOf (sO, tO) sEp = 0 ∧ epOf (sO, tO) sEp = 0 := by
          by_contra hne; rw [ite_eq_right hne] at hsc6; norm_num at hsc6
        dsimp only [t_tot']; rw [h00.1, ht0, mul_zero, zero_div]
      · have ht_pos : 0 < t_tot := lt_of_le_of_ne ht_tot_nn (Ne.symm ht0)
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hAt_pos : 0 < A_tot :=
          div_pos (mul_pos (by norm_num) ht_pos) (sq_pos_of_pos hg0)
        have hAq_pos : 0 < A_q :=
          div_pos (mul_pos (by norm_num) ht_pos) (mul_pos (sq_pos_of_pos hg0) hℓ_pos)
        dsimp only [score] at hsc6
        rw [ite_eq_right ht0] at hsc6
        have hdiv : totOf (sO, tO) sEp / A_tot ≤ 6 :=
          (le_add_of_nonneg_right (div_nonneg he_nn hAq_pos.le)).trans hsc6
        have hmul := (div_le_iff₀ hAt_pos).mp hdiv
        calc totOf (sO, tO) sEp ≤ 6 * A_tot := hmul
          _ = t_tot' := by dsimp only [t_tot', A_tot]; ring
    have hep_le : epOf (sO, tO) sEp ≤ t_q' := by
      have ht_nn : 0 ≤ totOf (sO, tO) sEp := Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      have he_nn : 0 ≤ epOf (sO, tO) sEp := Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      by_cases ht0 : t_tot = 0
      · dsimp only [score] at hsc6
        rw [ite_eq_left ht0] at hsc6
        have h00 : totOf (sO, tO) sEp = 0 ∧ epOf (sO, tO) sEp = 0 := by
          by_contra hne; rw [ite_eq_right hne] at hsc6; norm_num at hsc6
        dsimp only [t_q']; rw [h00.2, ht0, mul_zero, zero_div]
      · have ht_pos : 0 < t_tot := lt_of_le_of_ne ht_tot_nn (Ne.symm ht0)
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hAt_pos : 0 < A_tot :=
          div_pos (mul_pos (by norm_num) ht_pos) (sq_pos_of_pos hg0)
        have hAq_pos : 0 < A_q :=
          div_pos (mul_pos (by norm_num) ht_pos) (mul_pos (sq_pos_of_pos hg0) hℓ_pos)
        dsimp only [score] at hsc6; rw [ite_eq_right ht0] at hsc6
        have hdiv : epOf (sO, tO) sEp / A_q ≤ 6 :=
          (le_add_of_nonneg_left (div_nonneg ht_nn hAt_pos.le)).trans hsc6
        calc epOf (sO, tO) sEp ≤ 6 * A_q := (div_le_iff₀ hAq_pos).mp hdiv
          _ = t_q' := by dsimp only [t_q', A_q]; ring
    exact (thm_ly_simulation Dstat _ _ (unifFinsetPMF Q₂ hne) (μTEp i) hβ0 hβ1 hsol_stat hP_bd
      hP_ge hS_stat hScac_stat (htot_eq ▸ htot_le) (hep_eq ▸ hep_le)
      (div_nonneg (mul_nonneg (by norm_num) ht_tot_nn) (sq_nonneg g_i))
      (div_nonneg (mul_nonneg (by norm_num) ht_tot_nn)
        (mul_nonneg (sq_nonneg g_i) (Nat.cast_nonneg _)))
      hp0 (by linarith)).1 hp_half
  -- Step 5: Average `hfast_lb` over `sEp ∈ E₂fast` (and use `≥ 0` on `E₂ \ E₂fast`).
  let advTerm (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) : ℝ :=
    if hne : (goodQuerySet2 f i (μSEp i) (μTEp i) β δ_err C sO tO sEp).Nonempty then
      oneWayProtocolAdv (fun q : {q : Fin m // q ∈ goodQuerySet2 f i (μSEp i)
          (μTEp i) β δ_err C sO tO sEp} =>
          normalizedRow (epochSlice f i (sO q.1) tO) (μTEp i) (sEp q.1))
        (unifFinsetPMF _ hne) (μTEp i) (chooseM sEp)
    else 0
  have hterm_nn (sEp : Fin m → Fin (epochSize i) → (Fin k → Bool)) :
      0 ≤ ((μSE sEp).toReal / probE₂) * advTerm sEp := by
    refine mul_nonneg (div_nonneg ENNReal.toReal_nonneg hprobE₂_pos.le) ?_
    dsimp only [advTerm]; split_ifs
    · exact oneWayProtocolAdv_nonneg _ _ _ _
    · exact le_rfl
  change _ ≤ ∑ sEp ∈ E₂, ((μSE sEp).toReal / probE₂) * advTerm sEp
  by_cases hLB_nn : 0 ≤ LB
  · calc (1 / 2 : ℝ) * LB ≤ (∑ sEp ∈ E₂fast, (μSE sEp).toReal / probE₂) * LB :=
          mul_le_mul_of_nonneg_right hfast_half hLB_nn
      _ = ∑ sEp ∈ E₂fast, ((μSE sEp).toReal / probE₂) * LB := Finset.sum_mul _ _ _
      _ ≤ ∑ sEp ∈ E₂fast, ((μSE sEp).toReal / probE₂) * advTerm sEp :=
          Finset.sum_le_sum fun sEp hsEp => mul_le_mul_of_nonneg_left (hfast_lb sEp hsEp)
            (div_nonneg ENNReal.toReal_nonneg hprobE₂_pos.le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun sEp _ _ =>
          hterm_nn sEp
  · have hrhs_nn : (0 : ℝ) ≤ ∑ sEp ∈ E₂, ((μSE sEp).toReal / probE₂) * advTerm sEp :=
      Finset.sum_nonneg fun sEp _ => hterm_nn sEp
    linarith

end Papers.arxiv_2510_17717
