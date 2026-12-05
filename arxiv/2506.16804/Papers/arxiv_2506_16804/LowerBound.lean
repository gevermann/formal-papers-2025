module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Quantum
   versus Classical Separation in Simultaneous Number-on-Forehead Communication",
   arXiv:2506.16804, https://arxiv.org/abs/2506.16804. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16804.Defs
public import Papers.arxiv_2506_16804.Periodic
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Information Complexity and Randomized Simultaneous NOF Lower Bound

This module formalizes Section 3.3 (`Proof.tex` lines 72–240) and the main theorem
(`Introduction.tex` Theorem `\ref{main_theorem}`, `Proof.tex` lines 5–8) of Guangxu Yang and
Jiapeng Zhang, *"Quantum versus Classical Separation in Simultaneous Number-on-Forehead
Communication"* (`arXiv:2506.16804`):

* **Matching-valid normalization**: `DetSimNOFProtocol.normalizeMatching`, formalizing the
  without-loss-of-generality step that Charlie always outputs an edge of `M_{g(x, y)}`.
* **Entropy loss for low-error transcripts (`Lemma \ref{entropy_loss}`)**:
  `entropy_loss_of_threshold` (for arbitrary threshold `t₁ ∈ (0, 1 / 4)`) and its verbatim
  specialization `lemma_entropy_loss` at `t₁ = 1 / 8`.
* **Information complexity lower bound (`Theorem \ref{Information_complexity}`)**:
  `theorem_information_complexity_of_error` (for any error `δ < 1 / 4`) and its verbatim
  specialization `theorem_information_complexity` at `δ = 1 / 16`.
* **Main randomized simultaneous NOF lower bound (`Theorem \ref{main_theorem}`)**:
  `theorem_main_randomized_lower_bound` and `theorem_main_ecomplexity_lower_bound`, showing that
  for the explicit gadget `explicitRichGadget`, any public-coin randomized simultaneous NOF
  protocol solving `GHM ∘ g` with error `≤ 1 / 8` (in particular `< 1 / 8`) requires
  `Ω(n^{1/16})` bits of communication.
-/

public section

namespace Papers.arxiv_2506_16804

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Matching-Valid Normalization of Charlie's Output -/

namespace DetSimNOFProtocol

/-- Without-loss-of-generality normalization (`Proof.tex` line 114): modify Charlie so that if
his output is not an edge of `M_{g(x, y)}`, he outputs the fixed edge `(0, m + g(x, y))` with
bit `false`. This preserves Alice's and Bob's messages and cannot increase the error. -/
@[expose] noncomputable def normalizeMatching {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m)) :
    DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m) where
  aliceBits := P.aliceBits
  bobBits := P.bobBits
  alice := P.alice
  bob := P.bob
  charlie := fun mA mB x y ↦ by
    classical
    let out := P.charlie mA mB x y
    exact if InMatching (g x y) out.1 out.2.1 then out
      else (matchingLeft ⟨0, hm⟩, matchingRight (g x y) ⟨0, hm⟩, false)

/-- `normalizeMatching` preserves communication cost. -/
theorem normalizeMatching_commCost {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m)) :
    (P.normalizeMatching hm g).commCost = P.commCost := by
  simp only [commCost_eq, normalizeMatching]

/-- `normalizeMatching` preserves the local independentized transcript. -/
theorem normalizeMatching_localIndepTranscript {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m))) (z : BitString (2 * m)) :
    (P.normalizeMatching hm g).localIndepTranscript S T z = P.localIndepTranscript S T z := by
  simp only [localIndepTranscript_eq, normalizeMatching]

/-- After `normalizeMatching`, Charlie always outputs an edge in `M_{g(x, y)}`. -/
theorem normalizeMatching_inMatching {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (mA : BitString P.aliceBits) (mB : BitString P.bobBits)
    (x y : BitString (2 * m)) :
    InMatching (g x y)
      ((P.normalizeMatching hm g).charlie mA mB x y).1
      ((P.normalizeMatching hm g).charlie mA mB x y).2.1 := by
  dsimp [normalizeMatching]
  split_ifs with h
  · exact h
  · exact inMatching_matchingLeft_right (g x y) ⟨0, hm⟩

/-- Whenever `P` outputs a valid `GHM g` solution, `P.normalizeMatching hm g` also does. -/
theorem normalizeMatching_ghm_of_ghm {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    {x y z : BitString (2 * m)}
    (h : GHM g (x, y, z) (P.run x y z)) :
    GHM g (x, y, z) ((P.normalizeMatching hm g).run x y z) := by
  have him : InMatching (g x y) (P.run x y z).1 (P.run x y z).2.1 := h.inMatching
  have heq : (P.normalizeMatching hm g).run x y z = P.run x y z := by
    rw [run_eq, run_eq]
    dsimp [normalizeMatching]
    rw [run_eq] at him
    simp only [him, ite_true]
  rwa [heq]

end DetSimNOFProtocol

/-! ### Conditional Error Given a Local Independentized Transcript -/

/-- The conditional distribution `Z_τ` of `z ~ Uniform({0, 1}^{2m})` given that the local
independentized transcript `(P_A*(z), P_B*(z))` equals `τ` (`Proof.tex` lines 120–123). -/
noncomputable def transcriptCondZ {m : ℕ}
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m)))
    (τ : BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits)) :
    PMF (BitString (2 * m)) :=
  conditionalSnd
    ((PMF.uniformOfFintype (BitString (2 * m))).map fun z ↦ (P.localIndepTranscript S T z, z)) τ

/-- The conditional error `e_τ` of `P` (equivalently `P*`) under `μ(S, T)` conditioned on
`(P_A*(z), P_B*(z)) = τ` (`Proof.tex` line 125). -/
noncomputable def transcriptCondError {m : ℕ}
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m)))
    (τ : BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T,
    (S.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹ *
      ((transcriptCondZ P S T τ).toOuterMeasure
        {z | ¬ GHM g (x, y, z) (P.run x y z)}).toReal

/-- `transcriptCondError` is nonnegative. -/
theorem transcriptCondError_nonneg {m : ℕ}
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m)))
    (τ : BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits)) :
    0 ≤ transcriptCondError g P S T τ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Matching normalization preserves the conditional distribution `transcriptCondZ`. -/
private theorem transcriptCondZ_normalizeMatching {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m)))
    (τ : BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits)) :
    transcriptCondZ (P.normalizeMatching hm g) S T τ = transcriptCondZ P S T τ := by
  simp only [transcriptCondZ, DetSimNOFProtocol.normalizeMatching_localIndepTranscript]
  rfl

/-- Matching normalization cannot increase `transcriptCondError`. -/
private theorem transcriptCondError_normalizeMatching_le {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m)))
    (τ : BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits)) :
    transcriptCondError g (P.normalizeMatching hm g) S T τ ≤
      transcriptCondError g P S T τ := by
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [transcriptCondZ_normalizeMatching]
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
  refine (transcriptCondZ P S T τ).toOuterMeasure.mono fun z hz ↦ ?_
  exact mt (P.normalizeMatching_ghm_of_ghm hm g) hz

/-- The average of `transcriptCondError` over transcripts `τ` equals the distributional error of
`P` under `μ(S, T)` (`Proof.tex` line 127). -/
theorem expect_transcriptCondError_eq_distributionalError {m : ℕ}
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m))) (hS : S.Nonempty) (hT : T.Nonempty) :
    (∑ τ, (((PMF.uniformOfFintype (BitString (2 * m))).map
        (P.localIndepTranscript S T)) τ).toReal * transcriptCondError g P S T τ) =
      P.distributionalError (hardDist S T hS hT) (GHM g) := by
  classical
  let PZ := PMF.uniformOfFintype (BitString (2 * m))
  let Tmap := P.localIndepTranscript S T
  let joint := PZ.map fun z ↦ (Tmap z, z)
  have hfst : joint.map Prod.fst = PZ.map Tmap := by
    rw [PMF.map_comp]; rfl
  have havg_pair (x y : BitString (2 * m)) :
      (∑ τ, ((PZ.map Tmap) τ).toReal *
          ((transcriptCondZ P S T τ).toOuterMeasure
            {z | ¬ GHM g (x, y, z) (P.run x y z)}).toReal) =
        (PZ.toOuterMeasure {z | ¬ GHM g (x, y, z) (P.run x y z)}).toReal := by
    simp_rw [toOuterMeasure_toReal_eq_sum_ite]
    have hlaw : ∀ z : BitString (2 * m),
        (∑ τ, ((PZ.map Tmap) τ).toReal * (transcriptCondZ P S T τ z).toReal) = (PZ z).toReal := by
      intro z
      have hrec := congrArg (fun p : PMF _ ↦ (p.map Prod.snd z).toReal) (bind_conditionalSnd joint)
      have hsnd : joint.map Prod.snd = PZ := by rw [PMF.map_comp]; exact PMF.map_id PZ
      rw [hsnd, PMF.map_bind] at hrec
      simp only [PMF.map_comp, Function.comp_def, hfst, bind_apply_toReal] at hrec
      simpa only [transcriptCondZ, joint, PZ, Tmap,
        show (fun x : BitString (2 * m) ↦ x) = id from rfl, PMF.map_id] using hrec
    calc ∑ τ, ((PZ.map Tmap) τ).toReal *
            ∑ z, (transcriptCondZ P S T τ z).toReal *
              (if z ∈ {z | ¬ GHM g (x, y, z) (P.run x y z)} then (1 : ℝ) else 0)
        = ∑ τ, ∑ z, (((PZ.map Tmap) τ).toReal * (transcriptCondZ P S T τ z).toReal) *
            (if z ∈ {z | ¬ GHM g (x, y, z) (P.run x y z)} then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by ring
      _ = ∑ z, (∑ τ, ((PZ.map Tmap) τ).toReal * (transcriptCondZ P S T τ z).toReal) *
            (if z ∈ {z | ¬ GHM g (x, y, z) (P.run x y z)} then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul ..).symm
      _ = ∑ z, (PZ z).toReal *
            (if z ∈ {z | ¬ GHM g (x, y, z) (P.run x y z)} then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun z _ ↦ by rw [hlaw z]
  calc (∑ τ, ((PZ.map Tmap) τ).toReal * transcriptCondError g P S T τ)
      = ∑ x ∈ S, ∑ y ∈ T, (S.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹ *
          ∑ τ, ((PZ.map Tmap) τ).toReal *
            ((transcriptCondZ P S T τ).toOuterMeasure
              {z | ¬ GHM g (x, y, z) (P.run x y z)}).toReal := by
          simp only [transcriptCondError, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          exact Finset.sum_congr rfl fun τ _ ↦ by ring
    _ = ∑ x ∈ S, ∑ y ∈ T, (S.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹ *
          (PZ.toOuterMeasure {z | ¬ GHM g (x, y, z) (P.run x y z)}).toReal := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [havg_pair x y]
    _ = P.distributionalError (hardDist S T hS hT) (GHM g) := by
          rw [DetSimNOFProtocol.distributionalError_eq_toOuterMeasure, toOuterMeasure_apply_toReal,
            Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, hardDist_apply, toOuterMeasure_apply_toReal]
          have hSsum : ∀ x : BitString (2 * m),
              (∑ y : BitString (2 * m), ∑ z : BitString (2 * m),
                if (x, y, z) ∈ {xyz | ¬ GHM g xyz (P.run xyz.1 xyz.2.1 xyz.2.2)} then
                  (if x ∈ S ∧ y ∈ T then
                    (S.card : ℝ≥0∞)⁻¹ * (T.card : ℝ≥0∞)⁻¹ *
                      (Fintype.card (BitString (2 * m)) : ℝ≥0∞)⁻¹ else 0).toReal
                else 0) =
              if x ∈ S then ∑ y ∈ T, (S.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹ *
                ∑ z : BitString (2 * m),
                  if z ∈ {z | ¬ GHM g (x, y, z) (P.run x y z)} then (PZ z).toReal else 0
              else 0 := by
            intro x
            by_cases hx : x ∈ S
            · simp only [hx, true_and, ite_true]
              rw [← Finset.sum_subset (Finset.subset_univ T)]
              · refine Finset.sum_congr rfl fun y hy ↦ ?_
                simp only [hy, ite_true, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                simp only [Set.mem_ofPred_eq, PZ, PMF.uniformOfFintype_apply]
                split_ifs
                · simp
                · simp
              · intro y _ hy
                simp [hy]
            · simp [hx]
          simp_rw [hSsum, Finset.sum_ite_mem, Finset.univ_inter]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          split_ifs <;> rfl

/-! ### Fiber Cardinality Bound for Vertex-Disjoint Matching Equations -/

/-- If a family of matching edges `(matchingLeft (L q), matchingRight q (L q))` indexed by
`q ∈ A` has either pairwise distinct left endpoints or pairwise distinct right endpoints, then
fixing the parities `z_{ℓ_q} ⊕ z_{r_q} = w_q` for all `q ∈ A` leaves at most `2^(2m - |A|)`
strings `z ∈ {0, 1}^{2m}`. -/
private theorem card_parity_fiber_le {m : ℕ} (A : Finset (Fin m)) (L : Fin m → Fin m)
    (hdisj : Set.InjOn L (A : Set (Fin m)) ∨
      Set.InjOn (fun q ↦ matchingRight q (L q)) (A : Set (Fin m)))
    (w : A → Bool) :
    (Finset.univ.filter fun z : BitString (2 * m) ↦
      (fun q : A ↦ xor (z (matchingLeft (L q.1))) (z (matchingRight q.1 (L q.1)))) = w).card ≤
      2 ^ (2 * m - A.card) := by
  classical
  let F := Finset.univ.filter fun z : BitString (2 * m) ↦
    (fun q : A ↦ xor (z (matchingLeft (L q.1))) (z (matchingRight q.1 (L q.1)))) = w
  have hfrom_pivots (pivots : Finset (Fin (2 * m))) (hpcard : pivots.card = A.card)
      (hinj : ∀ z₁ ∈ F, ∀ z₂ ∈ F, (∀ k ∉ pivots, z₁ k = z₂ k) → z₁ = z₂) :
      F.card ≤ 2 ^ (2 * m - A.card) := by
    let compl := (Finset.univ : Finset (Fin (2 * m))) \ pivots
    have hcard_compl : compl.card = 2 * m - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ pivots), Finset.card_univ,
        Fintype.card_fin, hpcard]
    let restr : BitString (2 * m) → (compl → Bool) := fun z k ↦ z k.1
    have hrestr_inj : Set.InjOn restr (F : Set (BitString (2 * m))) := by
      intro z₁ hz₁ z₂ hz₂ heq
      refine hinj z₁ hz₁ z₂ hz₂ fun k hk ↦ ?_
      have hk' : k ∈ compl := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      exact congrFun heq ⟨k, hk'⟩
    calc F.card = (F.image restr).card := (Finset.card_image_of_injOn hrestr_inj).symm
      _ ≤ Fintype.card (compl → Bool) := Finset.card_le_univ _
      _ = 2 ^ compl.card := by simp
      _ = 2 ^ (2 * m - A.card) := by rw [hcard_compl]
  rcases hdisj with hL | hR
  · let pivots := A.image fun q ↦ matchingLeft (L q)
    have hpcard : pivots.card = A.card :=
      Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h ↦ hL hq₁ hq₂ (matchingLeft_injective h)
    refine hfrom_pivots pivots hpcard fun z₁ hz₁ z₂ hz₂ hcompl ↦ funext fun k ↦ ?_
    by_cases hk : k ∈ pivots
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have hr_not : matchingRight q (L q) ∉ pivots := by
        intro hmem
        obtain ⟨q', -, heq⟩ := Finset.mem_image.mp hmem
        exact matchingLeft_ne_matchingRight q (L q') (L q) heq
      have hr_eq : z₁ (matchingRight q (L q)) = z₂ (matchingRight q (L q)) := hcompl _ hr_not
      have hw1 := congrFun (Finset.mem_filter.mp hz₁).2 ⟨q, hq⟩
      have hw2 := congrFun (Finset.mem_filter.mp hz₂).2 ⟨q, hq⟩
      have hxor : xor (z₁ (matchingLeft (L q))) (z₁ (matchingRight q (L q))) =
          xor (z₂ (matchingLeft (L q))) (z₂ (matchingRight q (L q))) := hw1.trans hw2.symm
      rw [hr_eq] at hxor
      cases h1 : z₁ (matchingLeft (L q)) <;> cases h2 : z₂ (matchingLeft (L q)) <;>
        cases h3 : z₂ (matchingRight q (L q)) <;> simp_all
    · exact hcompl k hk
  · let pivots := A.image fun q ↦ matchingRight q (L q)
    have hpcard : pivots.card = A.card := Finset.card_image_of_injOn hR
    refine hfrom_pivots pivots hpcard fun z₁ hz₁ z₂ hz₂ hcompl ↦ funext fun k ↦ ?_
    by_cases hk : k ∈ pivots
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have hl_not : matchingLeft (L q) ∉ pivots := by
        intro hmem
        obtain ⟨q', -, heq⟩ := Finset.mem_image.mp hmem
        exact matchingLeft_ne_matchingRight q' (L q) (L q') heq.symm
      have hl_eq : z₁ (matchingLeft (L q)) = z₂ (matchingLeft (L q)) := hcompl _ hl_not
      have hw1 := congrFun (Finset.mem_filter.mp hz₁).2 ⟨q, hq⟩
      have hw2 := congrFun (Finset.mem_filter.mp hz₂).2 ⟨q, hq⟩
      have hxor : xor (z₁ (matchingLeft (L q))) (z₁ (matchingRight q (L q))) =
          xor (z₂ (matchingLeft (L q))) (z₂ (matchingRight q (L q))) := hw1.trans hw2.symm
      rw [hl_eq] at hxor
      cases h1 : z₂ (matchingLeft (L q)) <;> cases h2 : z₁ (matchingRight q (L q)) <;>
        cases h3 : z₂ (matchingRight q (L q)) <;> simp_all
    · exact hcompl k hk

/-- Choosing a subset `A ⊆ Q'` of cardinality `|(Q'.image f)|` on which `f` is injective. -/
private theorem exists_subset_injOn_card_image {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) :
    ∃ A : Finset α, A ⊆ s ∧ A.card = (s.image f).card ∧ Set.InjOn f (A : Set α) := by
  classical
  let pick : (s.image f) → α := fun b ↦ (Finset.mem_image.mp b.2).choose
  have hpick_mem (b : s.image f) : pick b ∈ s := (Finset.mem_image.mp b.2).choose_spec.1
  have hpick_eq (b : s.image f) : f (pick b) = b.1 := (Finset.mem_image.mp b.2).choose_spec.2
  have hpick_inj : Function.Injective pick := fun b₁ b₂ h ↦
    Subtype.ext ((hpick_eq b₁).symm.trans ((congrArg f h).trans (hpick_eq b₂)))
  let A : Finset α := Finset.univ.image pick
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
    exact hpick_mem b
  · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
  · intro a₁ ha₁ a₂ ha₂ hfeq
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp ha₂
    have hb : b₁ = b₂ := Subtype.ext ((hpick_eq b₁).symm.trans (hfeq.trans (hpick_eq b₂)))
    rw [hb]

/-! ### Entropy Loss Lemma (`Lemma \ref{entropy_loss}`) -/

/-- Generalized entropy loss for any low-error transcript `τ` (`e_τ < t₁ < 1 / 4`), given an
expanding subset `Q` of size `α = s²` covered by `g(S × T)` (`Proof.tex`,
Lemma `\ref{entropy_loss}`). Setting `t₁ = 1 / 8` recovers Lemma `\ref{entropy_loss}` verbatim;
setting `t₁ = 3 / 16` handles randomized protocols of error up to `1 / 8`. -/
theorem entropy_loss_of_threshold {m : ℕ} (hm : 1 ≤ m)
    {g : BitString (2 * m) → BitString (2 * m) → Fin m}
    {Q : Finset (Fin m)} {S T : Finset (BitString (2 * m))} {B t₁ : ℝ}
    (hQcard : Q.card = gadgetAlpha m)
    (hScard : S.card = gadgetSide m) (hTcard : T.card = gadgetSide m)
    (himg : (S ×ˢ T).image (fun p ↦ g p.1 p.2) = Q)
    (hQexp : ∀ Q' : Finset (Fin m), Q' ⊆ Q → gadgetAlpha m ≤ 2 * Q'.card →
      ∀ L : Fin m → Fin m,
        B ≤ ((Q'.image L).card : ℝ) ∨
          B ≤ ((Q'.image fun q ↦ matchingRight q (L q)).card : ℝ))
    (ht₁0 : 0 < t₁) (ht₁4 : t₁ < 1 / 4)
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (τ : BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits))
    (hτsupp : τ ∈ ((PMF.uniformOfFintype (BitString (2 * m))).map
      (P.localIndepTranscript S T)).support)
    (herr : transcriptCondError g P S T τ < t₁) :
    B * (1 - binEntropyBits (2 * t₁)) ≤
      entropy (PMF.uniformOfFintype (BitString (2 * m))) -
        entropy (transcriptCondZ P S T τ) := by
  classical
  have hm0 : 0 < m := by omega
  let P' := P.normalizeMatching hm0 g
  have herr' : transcriptCondError g P' S T τ < t₁ :=
    (transcriptCondError_normalizeMatching_le hm0 g P S T τ).trans_lt herr
  let Zτ := transcriptCondZ P S T τ
  have hZτ_eq : transcriptCondZ P' S T τ = Zτ := transcriptCondZ_normalizeMatching hm0 g P S T τ
  -- Step 1: `g` maps `S ×ˢ T` bijectively onto `Q`.
  have hSTcard : (S ×ˢ T).card = Q.card := by
    rw [Finset.card_product, hScard, hTcard, hQcard, gadgetAlpha_eq_sq, sq]
  have hg_inj : Set.InjOn (fun p : BitString (2 * m) × BitString (2 * m) ↦ g p.1 p.2)
      ((S ×ˢ T : Finset _) : Set _) := by
    refine Finset.injOn_of_card_image_eq ?_
    rw [himg, hSTcard]
  have hq_img (q : Q) : q.1 ∈ (S ×ˢ T).image (fun p ↦ g p.1 p.2) := by
    rw [himg]; exact q.2
  let gInv : Q → BitString (2 * m) × BitString (2 * m) := fun q ↦
    (Finset.mem_image.mp (hq_img q)).choose
  have hgInv_mem (q : Q) : gInv q ∈ S ×ˢ T :=
    (Finset.mem_image.mp (hq_img q)).choose_spec.1
  have hgInv_eq (q : Q) : g (gInv q).1 (gInv q).2 = q.1 :=
    (Finset.mem_image.mp (hq_img q)).choose_spec.2
  have hgInv_bij : ∀ p ∈ S ×ˢ T, ∃ q : Q, gInv q = p := by
    intro p hp
    have hgp : g p.1 p.2 ∈ Q := himg ▸ Finset.mem_image_of_mem _ hp
    refine ⟨⟨g p.1 p.2, hgp⟩, hg_inj (hgInv_mem _) hp (hgInv_eq _)⟩
  let e_q : Fin m → ℝ := fun q ↦
    if hq : q ∈ Q then
      (Zτ.toOuterMeasure {z | ¬ GHM g ((gInv ⟨q, hq⟩).1, (gInv ⟨q, hq⟩).2, z)
        (P'.run (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2 z)}).toReal
    else 0
  have heq_nn (q : Fin m) : 0 ≤ e_q q := by
    dsimp [e_q]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hsum_eq : ∑ q ∈ Q, e_q q = (Q.card : ℝ) * transcriptCondError g P' S T τ := by
    have hST_inv : (Q.card : ℝ) * ((S.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹) = 1 := by
      have hSTr : (Q.card : ℝ) = (S.card : ℝ) * (T.card : ℝ) := by
        rw [hQcard, hScard, hTcard, gadgetAlpha_eq_sq, sq, Nat.cast_mul]
      have hSp : (S.card : ℝ) ≠ 0 := by rw [hScard]; exact_mod_cast (gadgetSide_pos hm).ne'
      have hTp : (T.card : ℝ) ≠ 0 := by rw [hTcard]; exact_mod_cast (gadgetSide_pos hm).ne'
      rw [hSTr]
      field_simp
    have hsum_ST : (∑ q ∈ Q, e_q q) =
        ∑ p ∈ S ×ˢ T,
          (Zτ.toOuterMeasure {z | ¬ GHM g (p.1, p.2, z) (P'.run p.1 p.2 z)}).toReal := by
      refine Finset.sum_bij (fun q hq ↦ gInv ⟨q, hq⟩) (fun q hq ↦ hgInv_mem ⟨q, hq⟩) ?_ ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq
        have := congrArg (fun p : BitString (2 * m) × BitString (2 * m) ↦ g p.1 p.2) heq
        rwa [hgInv_eq ⟨q₁, hq₁⟩, hgInv_eq ⟨q₂, hq₂⟩] at this
      · intro p hp
        obtain ⟨⟨q, hq⟩, hqp⟩ := hgInv_bij p hp
        exact ⟨q, hq, hqp⟩
      · intro q hq
        simp only [e_q, hq, dite_true]
    rw [hsum_ST, Finset.sum_product]
    dsimp only [transcriptCondError]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hZτ_eq, ← mul_assoc, hST_inv, one_mul]
  -- Step 2: Second Markov inequality: `Q' = {q ∈ Q | e_q ≤ 2 * t₁}` has `2 * |Q'| ≥ α`.
  let Q' : Finset (Fin m) := Q.filter fun q ↦ e_q q ≤ 2 * t₁
  have hQ'sub : Q' ⊆ Q := Finset.filter_subset _ Q
  have hQ'card : gadgetAlpha m ≤ 2 * Q'.card := by
    have hbad_sum : ((Q \ Q').card : ℝ) * (2 * t₁) ≤ ∑ q ∈ Q \ Q', e_q q := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hnot : ¬ e_q q ≤ 2 * t₁ := by
        intro hle
        exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hle⟩)
      linarith
    have hsub_sum : ∑ q ∈ Q \ Q', e_q q ≤ ∑ q ∈ Q, e_q q :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun q _ _ ↦ heq_nn q
    have hQpos : (0 : ℝ) < (Q.card : ℝ) := by
      rw [hQcard]
      exact_mod_cast gadgetAlpha_pos hm
    have hstrict : ((Q \ Q').card : ℝ) * (2 * t₁) < (Q.card : ℝ) * t₁ := by
      calc ((Q \ Q').card : ℝ) * (2 * t₁) ≤ ∑ q ∈ Q, e_q q := hbad_sum.trans hsub_sum
        _ = (Q.card : ℝ) * transcriptCondError g P' S T τ := hsum_eq
        _ < (Q.card : ℝ) * t₁ := mul_lt_mul_of_pos_left herr' hQpos
    have h2bad : 2 * (Q \ Q').card < Q.card := by
      have : (2 * ((Q \ Q').card : ℝ)) < (Q.card : ℝ) := by nlinarith
      exact_mod_cast this
    have hsdiff : (Q \ Q').card + Q'.card = Q.card := by
      rw [Finset.card_sdiff_of_subset hQ'sub, Nat.sub_add_cancel (Finset.card_le_card hQ'sub)]
    omega
  -- Step 3: Extract Charlie's matching edge `(matchingLeft (L q), matchingRight q (L q))` and bit
  -- `v q` for each `q ∈ Q'`, independent of `z ∈ Z_τ`.
  let P'star := P'.localIndependentize S T
  have hcharlie_valid (q : Fin m) (hq : q ∈ Q) :
      InMatching q
        (P'star.charlie τ.1 τ.2 (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2).1
        (P'star.charlie τ.1 τ.2 (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2).2.1 := by
    have hmem := Finset.mem_product.mp (hgInv_mem ⟨q, hq⟩)
    have hge : g (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2 = q := hgInv_eq ⟨q, hq⟩
    have hstep :
        P'star.charlie τ.1 τ.2 (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2 =
          P'.charlie
            (fun k ↦ τ.1 (finProdFinEquiv (T.equivFin ⟨(gInv ⟨q, hq⟩).2, hmem.2⟩, k)))
            (fun k ↦ τ.2 (finProdFinEquiv (S.equivFin ⟨(gInv ⟨q, hq⟩).1, hmem.1⟩, k)))
            (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2 :=
      P'.localIndependentize_charlie_of_mem S T τ.1 τ.2 hmem.1 hmem.2
    rw [hstep]
    have hnorm := P.normalizeMatching_inMatching hm0 g
      (fun k ↦ τ.1 (finProdFinEquiv (T.equivFin ⟨(gInv ⟨q, hq⟩).2, hmem.2⟩, k)))
      (fun k ↦ τ.2 (finProdFinEquiv (S.equivFin ⟨(gInv ⟨q, hq⟩).1, hmem.1⟩, k)))
      (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2
    rw [hge] at hnorm
    exact hnorm
  let L : Fin m → Fin m := fun q ↦
    if hq : q ∈ Q then (inMatching_iff.mp (hcharlie_valid q hq)).choose else ⟨0, hm0⟩
  let v : Fin m → Bool := fun q ↦
    if hq : q ∈ Q then (P'star.charlie τ.1 τ.2 (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2).2.2 else false
  have hcharlie_eq (q : Fin m) (hq : q ∈ Q) :
      P'star.charlie τ.1 τ.2 (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2 =
        (matchingLeft (L q), matchingRight q (L q), v q) := by
    have hspec := (inMatching_iff.mp (hcharlie_valid q hq)).choose_spec
    have hL : L q = (inMatching_iff.mp (hcharlie_valid q hq)).choose := by simp [L, hq]
    have hv : v q = (P'star.charlie τ.1 τ.2 (gInv ⟨q, hq⟩).1 (gInv ⟨q, hq⟩).2).2.2 := by
      simp [v, hq]
    rw [hL, hv]
    exact Prod.ext hspec.1 (Prod.ext hspec.2 rfl)
  -- Step 4: Apply bipartite expansion to obtain `A ⊆ Q'` with `|A| ≥ B` and vertex-disjoint edges.
  have hexA : ∃ A : Finset (Fin m), A ⊆ Q' ∧ B ≤ (A.card : ℝ) ∧
      (Set.InjOn L (A : Set (Fin m)) ∨
        Set.InjOn (fun q ↦ matchingRight q (L q)) (A : Set (Fin m))) := by
    rcases hQexp Q' hQ'sub hQ'card L with hL | hR
    · obtain ⟨A, hAs, hAc, hAi⟩ := exists_subset_injOn_card_image Q' L
      exact ⟨A, hAs, hL.trans (by rw [hAc]), Or.inl hAi⟩
    · obtain ⟨A, hAs, hAc, hAi⟩ :=
        exists_subset_injOn_card_image Q' (fun q ↦ matchingRight q (L q))
      exact ⟨A, hAs, hR.trans (by rw [hAc]), Or.inr hAi⟩
  obtain ⟨A, hAQ', hAB, hAdisj⟩ := hexA
  -- Step 5: Define parity vector `u(z) ∈ {0, 1}^A` and bound its expected Hamming distance to `v`.
  let u : BitString (2 * m) → (A → Bool) := fun z q ↦
    xor (z (matchingLeft (L q.1))) (z (matchingRight q.1 (L q.1)))
  let vA : A → Bool := fun q ↦ v q.1
  have hrun_on_supp (q : A) (z : BitString (2 * m)) (hz : z ∈ Zτ.support) :
      P'.run (gInv ⟨q.1, hQ'sub (hAQ' q.2)⟩).1 (gInv ⟨q.1, hQ'sub (hAQ' q.2)⟩).2 z =
        (matchingLeft (L q.1), matchingRight q.1 (L q.1), vA q) := by
    have hqQ : q.1 ∈ Q := hQ'sub (hAQ' q.2)
    have hmem := Finset.mem_product.mp (hgInv_mem ⟨q.1, hqQ⟩)
    have hT : P.localIndepTranscript S T z = τ :=
      eq_of_mem_support_conditionalSnd_map _ _ hτsupp hz
    have hT' : P'.localIndepTranscript S T z = τ :=
      (P.normalizeMatching_localIndepTranscript hm0 g S T z).trans hT
    rw [← P'.localIndependentize_run_eq S T hmem.1 hmem.2 z, DetSimNOFProtocol.run_eq]
    have hmsg : (P'star.alice (gInv ⟨q.1, hqQ⟩).2 z, P'star.bob (gInv ⟨q.1, hqQ⟩).1 z) = τ :=
      (P'.localIndependentize_messages_eq S T _ _ z).trans hT'
    have hA : P'star.alice (gInv ⟨q.1, hqQ⟩).2 z = τ.1 := congrArg Prod.fst hmsg
    have hB : P'star.bob (gInv ⟨q.1, hqQ⟩).1 z = τ.2 := congrArg Prod.snd hmsg
    change P'star.charlie (P'star.alice (gInv ⟨q.1, hqQ⟩).2 z)
      (P'star.bob (gInv ⟨q.1, hqQ⟩).1 z) (gInv ⟨q.1, hqQ⟩).1 (gInv ⟨q.1, hqQ⟩).2 = _
    rw [hA, hB]
    exact hcharlie_eq q.1 hqQ
  have hhamming_le :
      (∑ w : A → Bool, ((Zτ.map u) w).toReal * (hammingDist w vA : ℝ)) ≤
        (2 * t₁) * (Fintype.card A : ℝ) := by
    rw [sum_map_mul]
    have hrew : (∑ z : BitString (2 * m), (Zτ z).toReal * (hammingDist (u z) vA : ℝ)) =
        ∑ q : A, e_q q.1 := by
      have hexp (z : BitString (2 * m)) :
          (hammingDist (u z) vA : ℝ) = ∑ q : A, if u z q ≠ vA q then (1 : ℝ) else 0 := by
        rw [hammingDist, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases h : u z q ≠ vA q <;> simp [h]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hqQ : q.1 ∈ Q := hQ'sub (hAQ' q.2)
      simp only [e_q, hqQ, dite_true, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ∈ Zτ.support
      · have hrun := hrun_on_supp q z hz
        have hiff : (u z q ≠ vA q) ↔
            z ∈ {z | ¬ GHM g ((gInv ⟨q.1, hqQ⟩).1, (gInv ⟨q.1, hqQ⟩).2, z)
              (P'.run (gInv ⟨q.1, hqQ⟩).1 (gInv ⟨q.1, hqQ⟩).2 z)} := by
          rw [Set.mem_ofPred_eq, hrun, ghm_iff, hgInv_eq ⟨q.1, hqQ⟩]
          simp only [inMatching_matchingLeft_right, true_and, u]
          exact ne_comm
        by_cases h : u z q ≠ vA q
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      · have hz0 : (Zτ z).toReal = 0 := by
          rw [PMF.mem_support_iff, not_not] at hz
          simp [hz]
        simp [hz0]
    rw [hrew]
    calc ∑ q : A, e_q q.1 ≤ ∑ _q : A, (2 * t₁) :=
          Finset.sum_le_sum fun q _ ↦ (Finset.mem_filter.mp (hAQ' q.2)).2
      _ = (2 * t₁) * (Fintype.card A : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  -- Step 6: Apply `Lemma \ref{fano}` to `u(Z_τ)`.
  have hent_u : entropy (Zτ.map u) ≤ (A.card : ℝ) * binEntropyBits (2 * t₁) := by
    have h := hamming_fano_inequality (Zτ.map u) vA (by linarith) (by linarith) hhamming_le
    simpa [Fintype.card_coe] using h
  -- Step 7: Bound `H(Z_τ | u(Z_τ)) ≤ 2m - |A|`.
  have hA_le_2m : A.card ≤ 2 * m := by
    calc A.card ≤ Q'.card := Finset.card_le_card hAQ'
      _ ≤ Q.card := Finset.card_le_card hQ'sub
      _ = gadgetAlpha m := hQcard
      _ ≤ m := gadgetAlpha_le m
      _ ≤ 2 * m := by omega
  have hcond_le : conditionalEntropy (Zτ.map fun z ↦ (u z, z)) ≤ (2 * m : ℝ) - (A.card : ℝ) := by
    rw [conditionalEntropy_eq_sum]
    have hfst : (Zτ.map fun z ↦ (u z, z)).map Prod.fst = Zτ.map u := by
      rw [PMF.map_comp]; rfl
    rw [hfst]
    calc ∑ w : A → Bool, ((Zτ.map u) w).toReal *
            entropy (conditionalSnd (Zτ.map fun z ↦ (u z, z)) w)
        ≤ ∑ w : A → Bool, ((Zτ.map u) w).toReal * ((2 * m : ℝ) - (A.card : ℝ)) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hw : (Zτ.map u) w = 0
          · simp [hw]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            let fiber := Finset.univ.filter fun z : BitString (2 * m) ↦ u z = w
            have hsupp_sub :
                (conditionalSnd (Zτ.map fun z ↦ (u z, z)) w).support ⊆ (fiber : Set _) := by
              intro z hz
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ z, eq_of_mem_support_conditionalSnd_map Zτ u hw hz⟩)
            have hfib_card : fiber.card ≤ 2 ^ (2 * m - A.card) :=
              card_parity_fiber_le A L hAdisj w
            have hfib_pos : 0 < fiber.card := by
              obtain ⟨z, hz⟩ := (conditionalSnd (Zτ.map fun z ↦ (u z, z)) w).support_nonempty
              exact Finset.card_pos.mpr ⟨z, Finset.mem_coe.mp (hsupp_sub hz)⟩
            calc entropy (conditionalSnd (Zτ.map fun z ↦ (u z, z)) w)
                ≤ Real.logb 2 (fiber.card : ℝ) :=
                  entropy_le_logb_card_of_support_subset _ hsupp_sub
              _ ≤ Real.logb 2 ((2 ^ (2 * m - A.card) : ℕ) : ℝ) :=
                  Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hfib_pos)
                    (Nat.cast_le.mpr hfib_card)
              _ = ((2 * m - A.card : ℕ) : ℝ) := by
                  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
                    Real.logb_self_eq_one one_lt_two, mul_one]
              _ = (2 * m : ℝ) - (A.card : ℝ) := by
                  rw [Nat.cast_sub hA_le_2m, Nat.cast_mul, Nat.cast_ofNat]
      _ = (2 * m : ℝ) - (A.card : ℝ) := by
          rw [← Finset.sum_mul, sum_toReal (Zτ.map u), one_mul]
  have hent_Z : entropy (PMF.uniformOfFintype (BitString (2 * m))) = (2 * m : ℝ) := by
    rw [entropy_uniform, BitString.card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  have hchain : entropy Zτ =
      entropy (Zτ.map u) + conditionalEntropy (Zτ.map fun z ↦ (u z, z)) := by
    have hinj : Function.Injective (fun z : BitString (2 * m) ↦ (u z, z)) :=
      fun _ _ h ↦ congrArg Prod.snd h
    have hfst : (Zτ.map fun z ↦ (u z, z)).map Prod.fst = Zτ.map u := by
      rw [PMF.map_comp]; rfl
    rw [conditionalEntropy, hfst, entropy_map_of_injective Zτ hinj]
    ring
  have hgap : 0 < 1 - binEntropyBits (2 * t₁) :=
    sub_pos.mpr (binEntropyBits_lt_one (by linarith))
  have hloss : (A.card : ℝ) * (1 - binEntropyBits (2 * t₁)) ≤
      entropy (PMF.uniformOfFintype (BitString (2 * m))) - entropy Zτ := by
    linarith
  exact (mul_le_mul_of_nonneg_right hAB hgap.le).trans hloss

/-- **Lemma `\ref{entropy_loss}`** (`Proof.tex` lines 134–240): for every message `τ` with
`e_τ < 1 / 8`, the entropy drop `H(Z) - H(Z | (P_A*(z), P_B*(z)) = τ)` is at least
`B * (1 - H₂(1 / 4)) = Ω(m^{5/16})`. -/
theorem lemma_entropy_loss {m : ℕ} (hm : 1 ≤ m)
    {g : BitString (2 * m) → BitString (2 * m) → Fin m}
    {Q : Finset (Fin m)} {S T : Finset (BitString (2 * m))} {B : ℝ}
    (hQcard : Q.card = gadgetAlpha m)
    (hScard : S.card = gadgetSide m) (hTcard : T.card = gadgetSide m)
    (himg : (S ×ˢ T).image (fun p ↦ g p.1 p.2) = Q)
    (hQexp : ∀ Q' : Finset (Fin m), Q' ⊆ Q → gadgetAlpha m ≤ 2 * Q'.card →
      ∀ L : Fin m → Fin m,
        B ≤ ((Q'.image L).card : ℝ) ∨
          B ≤ ((Q'.image fun q ↦ matchingRight q (L q)).card : ℝ))
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (τ : BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits))
    (hτsupp : τ ∈ ((PMF.uniformOfFintype (BitString (2 * m))).map
      (P.localIndepTranscript S T)).support)
    (herr : transcriptCondError g P S T τ < 1 / 8) :
    B * (1 - binEntropyBits (1 / 4)) ≤
      entropy (PMF.uniformOfFintype (BitString (2 * m))) -
        entropy (transcriptCondZ P S T τ) := by
  have h := entropy_loss_of_threshold hm hQcard hScard hTcard himg hQexp
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4) P τ hτsupp herr
  rwa [show 2 * (1 / 8 : ℝ) = 1 / 4 by norm_num] at h

/-! ### Information Complexity Lower Bound (`Theorem \ref{Information_complexity}`) -/

/-- Generalized information complexity lower bound for local independentized protocols with
distributional error at most `δ < 1 / 4` (`Proof.tex`, Theorem `\ref{Information_complexity}`). -/
theorem theorem_information_complexity_of_error {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ4 : δ < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ (g : BitString (2 * m) → BitString (2 * m) → Fin m),
        IsRichGadget g (gadgetSide m) →
        ∃ (S T : Finset (BitString (2 * m))) (hS : S.Nonempty) (hT : T.Nonempty),
          S.card = gadgetSide m ∧ T.card = gadgetSide m ∧
          ∀ P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
              (BitString (2 * m)) (GHMOutput m),
            P.distributionalError (hardDist S T hS hT) (GHM g) ≤ δ →
            c * (m : ℝ) ^ (5 / 16 : ℝ) ≤
              mutualInfo ((PMF.uniformOfFintype (BitString (2 * m))).map
                fun z ↦ (P.localIndepTranscript S T z, z)) := by
  obtain ⟨cB, hcB_pos, hbip⟩ := lemma_bipartite
  let t₁ : ℝ := (δ + 1 / 4) / 2
  have ht₁_gt : δ < t₁ := by dsimp [t₁]; linarith
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt hδ0 ht₁_gt
  have ht₁_lt4 : t₁ < 1 / 4 := by dsimp [t₁]; linarith
  have hfrac_pos : 0 < 1 - δ / t₁ := by
    rw [sub_pos, div_lt_one ht₁_pos]
    exact ht₁_gt
  have hgap_pos : 0 < 1 - binEntropyBits (2 * t₁) :=
    sub_pos.mpr (binEntropyBits_lt_one (by linarith))
  refine ⟨(1 - δ / t₁) * (1 - binEntropyBits (2 * t₁)) * cB, by positivity,
    fun {m} hm g hrich ↦ ?_⟩
  obtain ⟨Q, hQcard, hQexp⟩ := hbip m hm
  obtain ⟨S, T, hScard, hTcard, himg⟩ := hrich.exists_sets (by rwa [gadgetAlpha_eq_sq] at hQcard)
  have hS : S.Nonempty := Finset.card_pos.mp (hScard ▸ gadgetSide_pos hm)
  have hT : T.Nonempty := Finset.card_pos.mp (hTcard ▸ gadgetSide_pos hm)
  refine ⟨S, T, hS, hT, hScard, hTcard, fun P herr ↦ ?_⟩
  classical
  let PZ := PMF.uniformOfFintype (BitString (2 * m))
  let Tmap := P.localIndepTranscript S T
  let PT := PZ.map Tmap
  have hMI_eq : mutualInfo (PZ.map fun z ↦ (Tmap z, z)) =
      ∑ τ, (PT τ).toReal * (entropy PZ - entropy (transcriptCondZ P S T τ)) := by
    have hsnd : (PZ.map fun z ↦ (Tmap z, z)).map Prod.snd = PZ := by
      rw [PMF.map_comp]; exact PMF.map_id PZ
    have hfst : (PZ.map fun z ↦ (Tmap z, z)).map Prod.fst = PT := by
      rw [PMF.map_comp]; rfl
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hsnd, conditionalEntropy_eq_sum, hfst]
    calc entropy PZ - ∑ τ, (PT τ).toReal * entropy (transcriptCondZ P S T τ)
        = (∑ τ, (PT τ).toReal) * entropy PZ -
            ∑ τ, (PT τ).toReal * entropy (transcriptCondZ P S T τ) := by rw [sum_toReal PT, one_mul]
      _ = ∑ τ, (PT τ).toReal * entropy PZ -
            ∑ τ, (PT τ).toReal * entropy (transcriptCondZ P S T τ) := by rw [Finset.sum_mul]
      _ = ∑ τ, (PT τ).toReal * (entropy PZ - entropy (transcriptCondZ P S T τ)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun τ _ ↦ by ring
  have hterm_nn (τ) : 0 ≤ entropy PZ - entropy (transcriptCondZ P S T τ) := by
    rw [sub_nonneg, entropy_uniform]
    exact entropy_le_log_card _
  let good := Finset.univ.filter fun τ ↦ transcriptCondError g P S T τ < t₁
  have hgood_mass : 1 - δ / t₁ ≤ ∑ τ ∈ good, (PT τ).toReal := by
    have hbad_le : (∑ τ ∈ goodᶜ, (PT τ).toReal) * t₁ ≤
        ∑ τ, (PT τ).toReal * transcriptCondError g P S T τ := by
      rw [Finset.sum_mul]
      calc ∑ τ ∈ goodᶜ, (PT τ).toReal * t₁
          ≤ ∑ τ ∈ goodᶜ, (PT τ).toReal * transcriptCondError g P S T τ := by
            refine Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hnot : ¬ transcriptCondError g P S T τ < t₁ := by
              simpa [good] using hτ
            linarith
        _ ≤ ∑ τ, (PT τ).toReal * transcriptCondError g P S T τ :=
            Finset.sum_le_univ_sum_of_nonneg fun τ ↦
              mul_nonneg ENNReal.toReal_nonneg (transcriptCondError_nonneg g P S T τ)
    have havg := expect_transcriptCondError_eq_distributionalError g P S T hS hT
    have hbad_div : ∑ τ ∈ goodᶜ, (PT τ).toReal ≤ δ / t₁ := by
      rw [le_div_iff₀ ht₁_pos]
      exact hbad_le.trans (havg.symm ▸ herr)
    have hsum1 : ∑ τ ∈ good, (PT τ).toReal + ∑ τ ∈ goodᶜ, (PT τ).toReal = 1 := by
      rw [Finset.sum_add_sum_compl, sum_toReal PT]
    linarith
  have hB0 : 0 ≤ cB * (m : ℝ) ^ (5 / 16 : ℝ) :=
    mul_nonneg hcB_pos.le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  rw [hMI_eq]
  calc (1 - δ / t₁) * (1 - binEntropyBits (2 * t₁)) * cB * (m : ℝ) ^ (5 / 16 : ℝ)
      = (1 - δ / t₁) * ((cB * (m : ℝ) ^ (5 / 16 : ℝ)) * (1 - binEntropyBits (2 * t₁))) := by ring
    _ ≤ (∑ τ ∈ good, (PT τ).toReal) *
          ((cB * (m : ℝ) ^ (5 / 16 : ℝ)) * (1 - binEntropyBits (2 * t₁))) :=
        mul_le_mul_of_nonneg_right hgood_mass (mul_nonneg hB0 hgap_pos.le)
    _ = ∑ τ ∈ good, (PT τ).toReal *
          ((cB * (m : ℝ) ^ (5 / 16 : ℝ)) * (1 - binEntropyBits (2 * t₁))) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ τ ∈ good, (PT τ).toReal * (entropy PZ - entropy (transcriptCondZ P S T τ)) := by
        refine Finset.sum_le_sum fun τ hτ ↦ ?_
        by_cases hsupp : τ ∈ PT.support
        · exact mul_le_mul_of_nonneg_left
            (entropy_loss_of_threshold hm hQcard hScard hTcard himg hQexp ht₁_pos ht₁_lt4
              P τ hsupp (Finset.mem_filter.mp hτ).2) ENNReal.toReal_nonneg
        · have h0 : PT τ = 0 := (PMF.mem_support_iff PT τ).not.mp hsupp |> not_not.mp
          simp [h0]
    _ ≤ ∑ τ, (PT τ).toReal * (entropy PZ - entropy (transcriptCondZ P S T τ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun τ ↦
          mul_nonneg ENNReal.toReal_nonneg (hterm_nn τ)

/-- **Theorem `\ref{Information_complexity}`** (`Proof.tex` lines 76–81): for any `α`-rich gadget
`g`, there exist sets `S, T ⊆ {0, 1}^{2m}` of size `s = √α` such that every deterministic protocol
for `GHM ∘ g` with error at most `1 / 16` under `μ(S, T)` satisfies
`I(Z; P*) ≥ Ω(m^{5/16})`. -/
theorem theorem_information_complexity :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ (g : BitString (2 * m) → BitString (2 * m) → Fin m),
        IsRichGadget g (gadgetSide m) →
        ∃ (S T : Finset (BitString (2 * m))) (hS : S.Nonempty) (hT : T.Nonempty),
          S.card = gadgetSide m ∧ T.card = gadgetSide m ∧
          ∀ P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
              (BitString (2 * m)) (GHMOutput m),
            P.distributionalError (hardDist S T hS hT) (GHM g) ≤ 1 / 16 →
            c * (m : ℝ) ^ (5 / 16 : ℝ) ≤
              mutualInfo ((PMF.uniformOfFintype (BitString (2 * m))).map
                fun z ↦ (P.localIndepTranscript S T z, z)) :=
  theorem_information_complexity_of_error (by norm_num) (by norm_num)

/-! ### Main Theorem (`Theorem \ref{main_theorem}`) -/

/-- Upper bound `I(Z; P*) ≤ s * CC(P)` when `|S| = |T| = s` (`Proof.tex` line 83). -/
private theorem mutualInfo_localIndepTranscript_le_commCost {m s : ℕ}
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m))) (hS : S.card = s) (hT : T.card = s) :
    mutualInfo ((PMF.uniformOfFintype (BitString (2 * m))).map
      fun z ↦ (P.localIndepTranscript S T z, z)) ≤ (s : ℝ) * (P.commCost : ℝ) := by
  let PZ := PMF.uniformOfFintype (BitString (2 * m))
  let Tmap := P.localIndepTranscript S T
  have hfst : (PZ.map fun z ↦ (Tmap z, z)).map Prod.fst = PZ.map Tmap := by
    rw [PMF.map_comp]; rfl
  calc mutualInfo (PZ.map fun z ↦ (Tmap z, z))
      ≤ entropy (PZ.map Tmap) := by
          rw [← hfst]
          exact mutualInfo_le_entropy_map_fst _
    _ ≤ Real.logb 2 (Fintype.card
          (BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits)) : ℝ) :=
        entropy_le_log_card _
    _ = (s : ℝ) * (P.commCost : ℝ) := by
        rw [Fintype.card_prod, BitString.card, BitString.card, ← pow_add, Nat.cast_pow,
          Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
          hS, hT, DetSimNOFProtocol.commCost_eq]
        push_cast
        ring

/-- **Theorem `\ref{main_theorem}`** (`Introduction.tex` lines 39–41, `Proof.tex` lines 5–8):
for the explicit gadget `explicitRichGadget`, any public-coin randomized simultaneous NOF protocol
solving `GHM ∘ g` with worst-case error at most `1 / 8` (in particular `< 1 / 8`) has worst-case
communication cost at least `Ω(n^{1/16})` bits (where `n = 2m`). -/
theorem theorem_main_randomized_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} (hm : 1 ≤ m),
      let g := explicitRichGadget m (gadgetSide m) (by omega)
      ∀ (μ : RandSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
          (BitString (2 * m)) (GHMOutput m)) (C : ℕ),
        (DetSimNOFProtocol.randomizedCost _ _ _ _).Solves μ (1 / 8) (GHM g) Set.univ →
        PMF.maxCost DetSimNOFProtocol.commCost μ ≤ C →
        c * ((2 * m : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ (C : ℝ) := by
  obtain ⟨c₁, hc₁_pos, hIC⟩ :=
    theorem_information_complexity_of_error (δ := 1 / 8) (by norm_num) (by norm_num)
  let c : ℝ := c₁ / (2 : ℝ) ^ (1 / 16 : ℝ)
  have hc_pos : 0 < c := div_pos hc₁_pos (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c, hc_pos, fun {m} hm ↦ ?_⟩
  dsimp only
  let g := explicitRichGadget m (gadgetSide m) (by omega)
  have hrich : IsRichGadget g (gadgetSide m) :=
    isRichGadget_explicitRichGadget (by omega) (gadgetAlpha_eq_sq m ▸ gadgetAlpha_le m)
  obtain ⟨S, T, hS, hT, hScard, hTcard, hdet⟩ := hIC hm g hrich
  intro μ C hsolves hcost
  obtain ⟨P, hPsupp, hPerr⟩ := hsolves.exists_distributionalError_le (hardDist S T hS hT)
    (fun _ _ ↦ trivial)
  have hMI := hdet P (by rwa [DetSimNOFProtocol.distributionalError_eq])
  have hMI_le := mutualInfo_localIndepTranscript_le_commCost P S T hScard hTcard
  have hPC : P.commCost ≤ C := by
    have h1 : (P.commCost : ℕ∞) ≤ PMF.maxCost DetSimNOFProtocol.commCost μ :=
      PMF.le_maxCost hPsupp
    exact_mod_cast h1.trans hcost
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hs_le : (gadgetSide m : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hs4 : ((gadgetSide m : ℝ)) ^ (4 : ℕ) ≤ (m : ℝ) := by
      exact_mod_cast gadgetSide_pow_four_le m
    calc (gadgetSide m : ℝ)
        = (((gadgetSide m : ℝ)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num
      _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hs4 (by norm_num)
  have hpow_split : (m : ℝ) ^ (5 / 16 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    congr 1; norm_num
  have hC_ge_m : c₁ * (m : ℝ) ^ (1 / 16 : ℝ) ≤ (C : ℝ) := by
    have h1 : (m : ℝ) ^ (1 / 4 : ℝ) * (c₁ * (m : ℝ) ^ (1 / 16 : ℝ)) ≤
        (m : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) := by
      calc (m : ℝ) ^ (1 / 4 : ℝ) * (c₁ * (m : ℝ) ^ (1 / 16 : ℝ))
          = c₁ * (m : ℝ) ^ (5 / 16 : ℝ) := by rw [hpow_split]; ring
        _ ≤ (gadgetSide m : ℝ) * (P.commCost : ℝ) := hMI.trans hMI_le
        _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) := by
            have hPCr : (P.commCost : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hPC
            gcongr
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hm_pos _)
  have h2m_pow : ((2 * m : ℕ) : ℝ) ^ (1 / 16 : ℝ) =
      (2 : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hm_pos.le]
  calc c * ((2 * m : ℕ) : ℝ) ^ (1 / 16 : ℝ)
      = c₁ * (m : ℝ) ^ (1 / 16 : ℝ) := by
          rw [h2m_pow]
          dsimp [c]
          have h2ne : (2 : ℝ) ^ (1 / 16 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          field_simp [h2ne]
    _ ≤ (C : ℝ) := hC_ge_m

/-- **Theorem `\ref{main_theorem}` in `ℕ∞` communication-complexity form**:
`simNOFecomplexity (1 / 8) (GHM g) ≥ ⌈c · (2m)^{1/16}⌉` for the explicit rich gadget `g`. -/
theorem theorem_main_ecomplexity_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} (hm : 1 ≤ m),
      let g := explicitRichGadget m (gadgetSide m) (by omega)
      ((Nat.ceil (c * ((2 * m : ℕ) : ℝ) ^ (1 / 16 : ℝ)) : ℕ) : ℕ∞) ≤
        simNOFecomplexity (1 / 8) (GHM g) := by
  obtain ⟨c, hc_pos, hmain⟩ := theorem_main_randomized_lower_bound
  refine ⟨c, hc_pos, fun {m} hm ↦ ?_⟩
  dsimp only
  rw [simNOFecomplexity_eq, RandomizedCost.le_ecomplexity_iff,
    DetSimNOFProtocol.randomizedCost_cost]
  intro μ hsolves
  cases hcost : PMF.maxCost DetSimNOFProtocol.commCost μ with
  | top => exact le_top
  | coe C =>
    have hle := hmain hm μ C hsolves (le_of_eq hcost)
    exact_mod_cast Nat.ceil_le.mpr hle

end Papers.arxiv_2506_16804
