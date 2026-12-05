module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Chun Chang, Isao Echizen,
   "Steganography Beyond Space-Time with Chain of Multimodal AI", arXiv:2502.18547,
   https://arxiv.org/abs/2502.18547, DOI: https://doi.org/10.1038/s41598-025-97238-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18547.BiasedSoftmax
public import Papers.arxiv_2502_18547.BinomialDecoding
public import Papers.arxiv_2502_18547.Defs

import Mathlib.Tactic.NormNum

/-!
# Multimodal Pipeline Orthogonality & Non-Vacuity Witnesses (`arXiv:2502.18547`)

Linguistic-domain invariance (orthogonality) and end-to-end recovery results for the six-stage
multimodal AI steganography chain (Eqs. (1)–(3), (7)–(11), Preliminaries Robustness,
`main.tex:130, 145-262`) of Chang and Echizen (`arXiv:2502.18547`), together with unconditional
non-degenerate joint-hypothesis witnesses on concrete intended-domain objects.

## Main results

- `Papers.arxiv_2502_18547.zeroBitContainerDetected_of_audio_eq` and
  `isMultiBitContainerDecision_of_audio_eq`: exact invariance of zero-bit and multi-bit decoding
  under arbitrary visual manipulations (resampling, face-swapping) leaving the audio stream intact.
- `Papers.arxiv_2502_18547.zeroBitContainerDetected_of_transcript_eq` and
  `isMultiBitContainerDecision_of_transcript_eq`: linguistic-domain orthogonality under arbitrary
  transcript-preserving audiovisual attacks (resampling, face-swapping, voice-cloning, hybrid).
- `Papers.arxiv_2502_18547.decodeTranscript_encodeContainer`,
  `zeroBitContainerDetected_encodeContainer_attack`, and
  `isMultiBitContainerDecision_encodeContainer_attack`: end-to-end encode-attack-decode recovery.
- `Papers.arxiv_2502_18547.isMultiBitContainerDecision_iff_max_count`: container-level
  equivalence between Eq. (15) argmin survival decoding and maximum keyword-count decoding.
- `Papers.arxiv_2502_18547.concrete_softmax_amplification_witness`,
  `zeroBitFalseAlarm_witness_two`, `concrete_multiBit_decoding_witness`, and
  `concrete_pipeline_hybrid_attack_witness`: non-degenerate concrete witnesses using paper defaults
  (`δ = 1/2`, `α = 4`, `θ = 3/100`).
-/

public section

namespace Papers.arxiv_2502_18547

open scoped unitInterval Cslib.Probability.PMF

/-! ### Linguistic-Domain Orthogonality & Pipeline Invariance (`main.tex:130, 150-262`) -/

section PipelineInvariance

variable {Container Video Audio Token Key : Type*}

/-- Any two query containers with identical demultiplexed audio stream (e.g. differing by video
resampling or visual face-swapping) yield identical decoded transcripts. -/
theorem decodeTranscript_of_audio_eq
    (p : MultimodalPipeline Container Video Audio Token Key)
    {c₁ c₂ : Container} (haudio : (p.demux c₁).2 = (p.demux c₂).2) :
    decodeTranscript p c₁ = decodeTranscript p c₂ := by
  simp only [decodeTranscript_eq, haudio]

/-- Zero-bit detection is strictly invariant under any audiovisual manipulation preserving the
decoded transcript (`main.tex:130`). -/
theorem zeroBitContainerDetected_of_transcript_eq [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (θ : ℝ) (W : Finset Token) {c₁ c₂ : Container}
    (htr : decodeTranscript p c₁ = decodeTranscript p c₂) :
    ZeroBitContainerDetected p δ θ W c₁ ↔ ZeroBitContainerDetected p δ θ W c₂ := by
  simp only [zeroBitContainerDetected_iff, htr]

/-- Multi-bit argmin decoding is strictly invariant under any audiovisual manipulation preserving
the decoded transcript (`main.tex:130`). -/
theorem isMultiBitContainerDecision_of_transcript_eq [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (keyset : Key → Finset Token) {c₁ c₂ : Container}
    (htr : decodeTranscript p c₁ = decodeTranscript p c₂) (k : Key) :
    IsMultiBitContainerDecision p δ keyset c₁ k ↔
      IsMultiBitContainerDecision p δ keyset c₂ k := by
  simp only [isMultiBitContainerDecision_iff, htr]

/-- Zero-bit detection is strictly invariant under purely visual manipulations (such as spatial
resampling or face-swapping) that preserve the audio stream. -/
theorem zeroBitContainerDetected_of_audio_eq [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (θ : ℝ) (W : Finset Token) {c₁ c₂ : Container}
    (haudio : (p.demux c₁).2 = (p.demux c₂).2) :
    ZeroBitContainerDetected p δ θ W c₁ ↔ ZeroBitContainerDetected p δ θ W c₂ :=
  zeroBitContainerDetected_of_transcript_eq p δ θ W (decodeTranscript_of_audio_eq p haudio)

/-- Multi-bit argmin decoding is strictly invariant under purely visual manipulations preserving
the audio stream. -/
theorem isMultiBitContainerDecision_of_audio_eq [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (δ : I) (keyset : Key → Finset Token) {c₁ c₂ : Container}
    (haudio : (p.demux c₁).2 = (p.demux c₂).2) (k : Key) :
    IsMultiBitContainerDecision p δ keyset c₁ k ↔
      IsMultiBitContainerDecision p δ keyset c₂ k :=
  isMultiBitContainerDecision_of_transcript_eq p δ keyset
    (decodeTranscript_of_audio_eq p haudio) k

/-- Under round-trip demultiplexing (`demux (mux v a) = (v, a)`) and speech narration/transcription
consistency (`stt (tts t a) = t`), decoding `encodeContainer p c k` recovers the exact stego
transcript `p.gen (p.stt (p.demux c).2) k` (Eqs. (1)–(3), (7)–(11)). -/
theorem decodeTranscript_encodeContainer
    (p : MultimodalPipeline Container Video Audio Token Key)
    (hdemux : ∀ v a, p.demux (p.mux v a) = (v, a))
    (hstt : ∀ t a, p.stt (p.tts t a) = t)
    (c : Container) (k : Key) :
    decodeTranscript p (encodeContainer p c k) = p.gen (p.stt (p.demux c).2) k := by
  simp only [decodeTranscript_eq, encodeContainer_eq, hdemux, hstt]

/-- End-to-end zero-bit recovery under any transcript-preserving audiovisual attack `attack`. -/
theorem zeroBitContainerDetected_encodeContainer_attack [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (hdemux : ∀ v a, p.demux (p.mux v a) = (v, a))
    (hstt : ∀ t a, p.stt (p.tts t a) = t)
    (attack : Container → Container)
    (hattack : ∀ c, decodeTranscript p (attack c) = decodeTranscript p c)
    (δ : I) (θ : ℝ) (W : Finset Token) (c : Container) (k : Key) :
    ZeroBitContainerDetected p δ θ W (attack (encodeContainer p c k)) ↔
      let stego := p.gen (p.stt (p.demux c).2) k
      ZeroBitDetected stego.length δ θ (listKeywordCount stego W) := by
  rw [zeroBitContainerDetected_of_transcript_eq p δ θ W (hattack _),
    zeroBitContainerDetected_iff, decodeTranscript_encodeContainer p hdemux hstt c k]

/-- End-to-end multi-bit recovery under any transcript-preserving audiovisual attack `attack`. -/
theorem isMultiBitContainerDecision_encodeContainer_attack [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    (hdemux : ∀ v a, p.demux (p.mux v a) = (v, a))
    (hstt : ∀ t a, p.stt (p.tts t a) = t)
    (attack : Container → Container)
    (hattack : ∀ c, decodeTranscript p (attack c) = decodeTranscript p c)
    (δ : I) (keyset : Key → Finset Token) (c : Container) (k k_out : Key) :
    IsMultiBitContainerDecision p δ keyset (attack (encodeContainer p c k)) k_out ↔
      let stego := p.gen (p.stt (p.demux c).2) k
      ∀ k' : Key,
        binomialSF stego.length δ (listKeywordCount stego (keyset k_out)) ≤
          binomialSF stego.length δ (listKeywordCount stego (keyset k')) := by
  rw [isMultiBitContainerDecision_of_transcript_eq p δ keyset (hattack _) k_out,
    isMultiBitContainerDecision_iff, decodeTranscript_encodeContainer p hdemux hstt c k]

/-- Container-level multi-bit argmin decoding (Eq. (15)) is equivalent to maximizing the keyword
count `listKeywordCount` whenever `0 < δ < 1`. -/
theorem isMultiBitContainerDecision_iff_max_count [DecidableEq Token]
    (p : MultimodalPipeline Container Video Audio Token Key)
    {δ : I} (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1)
    (keyset : Key → Finset Token) (c : Container) (k : Key) :
    IsMultiBitContainerDecision p δ keyset c k ↔
      ∀ k' : Key,
        listKeywordCount (decodeTranscript p c) (keyset k') ≤
          listKeywordCount (decodeTranscript p c) (keyset k) := by
  rw [isMultiBitContainerDecision_iff]
  let ts := decodeTranscript p c
  constructor
  · intro hmin k'
    by_contra hnot
    have hlt : listKeywordCount ts (keyset k) < listKeywordCount ts (keyset k') :=
      not_le.mp hnot
    have hsf := binomialSF_strictAntiOn ts.length hδ0 hδ1 hlt
      (listKeywordCount_le_length ts (keyset k'))
    exact not_lt_of_ge (hmin k') hsf
  · intro hmax k'
    exact binomialSF_antitone ts.length δ (hmax k')

end PipelineInvariance

/-! ### Unconditional Non-Degenerate Concrete Witnesses -/

/-- Non-degenerate concrete witness for Eqs. (4)–(6) using the paper's default selection ratio
`δ = 1/2` (`main.tex:170`) and default bias `α = 4` (`main.tex:181`) on a 4-token vocabulary
with non-uniform logits `![1, 0, 2, -1]`. -/
theorem concrete_softmax_amplification_witness :
    let W : Finset (Fin 4) := {0, 1}
    let z : Fin 4 → ℝ := ![1, 0, 2, -1]
    (keywordRatio W : ℝ) = 1 / 2 ∧
      W.Nonempty ∧
      W ≠ Finset.univ ∧
      keywordMass z W 0 < keywordMass z W 4 ∧
      biasedSoftmax z W 0 0 < biasedSoftmax z W 4 0 ∧
      biasedSoftmax z W 4 2 < biasedSoftmax z W 0 2 ∧
      dist (biasedSoftmaxPMF z W 4) (biasedSoftmaxPMF z W 0) ≤ Real.sqrt 2 := by
  intro W z
  have hWne : W.Nonempty := ⟨0, by decide⟩
  have hWuniv : W ≠ Finset.univ := by decide
  have hcard : W.card = 2 := by decide
  have hratio : (keywordRatio W : ℝ) = 1 / 2 := by
    rw [keywordRatio_coe, hcard, Fintype.card_fin]
    norm_num
  have hmass : keywordMass z W 0 < keywordMass z W 4 :=
    keywordMass_gt_unbiased z hWne hWuniv (by norm_num)
  have hmem : biasedSoftmax z W 0 0 < biasedSoftmax z W 4 0 :=
    biasedSoftmax_gt_unbiased_of_mem z hWuniv (by norm_num) (by decide)
  have hnotmem : biasedSoftmax z W 4 2 < biasedSoftmax z W 0 2 :=
    biasedSoftmax_lt_unbiased_of_notMem z hWne (by norm_num) (by decide)
  have htv : dist (biasedSoftmaxPMF z W 4) (biasedSoftmaxPMF z W 0) ≤ Real.sqrt 2 := by
    have h := dist_biasedSoftmaxPMF_le_sqrt_half_bias (V := Fin 4) z W (α := 4) (by norm_num)
    have h42 : (4 : ℝ) / 2 = 2 := by norm_num
    simpa [h42] using h
  exact ⟨hratio, hWne, hWuniv, hmass, hmem, hnotmem, htv⟩

/-- Concrete witness for the discrete false-alarm analysis of Eqs. (13)–(14) at `n = 2`,
default `δ = 1/2`, and default threshold `θ = 3/100`: `SF(2) = 0 < 3/100` while
`SF(1) = 1/4 ≥ 3/100`, so the exact null false-alarm rate of Eq. (14) equals `1/4 > 3/100`,
whereas the inclusive upper-tail rule `ℙ(T ≥ t) ≤ 3/100` maintains false-alarm rate `≤ 3/100`. -/
theorem zeroBitFalseAlarm_witness_two :
    let δ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let θ : ℝ := 3 / 100
    binomialSF 2 δ 0 = 3 / 4 ∧
      binomialSF 2 δ 1 = 1 / 4 ∧
      binomialSF 2 δ 2 = 0 ∧
      (ProbabilityTheory.binomial 2 δ).real {t : ℕ | ZeroBitDetected 2 δ θ t} = 1 / 4 ∧
      (ProbabilityTheory.binomial 2 δ).real {t : ℕ | inclusiveUpperTail 2 δ t ≤ θ} ≤ θ := by
  intro δ θ
  have hsf0 : binomialSF 2 δ 0 = 3 / 4 := by
    simp only [binomialSF_zero]
    norm_num [δ]
  have hsf1 : binomialSF 2 δ 1 = 1 / 4 := by
    rw [binomialSF_eq_one_sub, binomialCDF_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [δ]
  have hsf2 : binomialSF 2 δ 2 = 0 := binomialSF_self 2 δ
  have hset : {t : ℕ | ZeroBitDetected 2 δ θ t} = Set.Ici 2 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, zeroBitDetected_iff]
    constructor
    · intro ht
      by_contra hlt
      have hle : t ≤ 1 := by omega
      have hge := binomialSF_antitone 2 δ hle
      rw [hsf1] at hge
      have : (1 / 4 : ℝ) < 3 / 100 := lt_of_le_of_lt hge ht
      norm_num at this
    · intro hge
      rw [binomialSF_of_le 2 δ hge]
      norm_num [θ]
  have hprob : (ProbabilityTheory.binomial 2 δ).real {t : ℕ | ZeroBitDetected 2 δ θ t} = 1 / 4 := by
    rw [hset]
    have h2 : (Set.Ici (2 : ℕ) : Set ℕ) = Set.Ioi 1 := by
      ext k
      simp [Nat.succ_le_iff]
    rw [h2, ← binomialSF_eq_measureReal_Ioi, hsf1]
  have hincl : (ProbabilityTheory.binomial 2 δ).real {t : ℕ | inclusiveUpperTail 2 δ t ≤ θ} ≤ θ :=
    inclusiveUpperTail_falseAlarm_le 2 δ (by norm_num [θ])
  exact ⟨hsf0, hsf1, hsf2, hprob, hincl⟩

/-- Non-degenerate concrete 2-bit (`|K| = 4 = 2^2`) witness for Eq. (15) multi-bit argmin
decoding with uniform ratio `δ = 1/2`: key `0` uniquely maximizes keyword count and is the unique
Eq. (15) survival-function minimizer. -/
theorem concrete_multiBit_decoding_witness :
    let δ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let keyset : Fin 4 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {1, 3}, {2, 3}]
    let tokens : Fin 3 → Fin 4 := ![0, 1, 0]
    symbolCapacity (Fin 4) = 2 ∧
      (∀ k : Fin 4, keywordRatio (keyset k) = δ) ∧
      IsMultiBitDecision δ keyset tokens 0 ∧
      ∀ k : Fin 4, IsMultiBitDecision δ keyset tokens k → k = 0 := by
  intro δ keyset tokens
  have hcap : symbolCapacity (Fin 4) = 2 :=
    symbolCapacity_of_card_eq_two_pow (b := 2) (by decide)
  have hratios : ∀ k : Fin 4, keywordRatio (keyset k) = δ := by
    intro k
    apply Subtype.ext
    rw [keywordRatio_coe, Fintype.card_fin]
    fin_cases k <;> norm_num [keyset, δ]
  have hmax : IsMaxKeywordKey keyset tokens 0 := by
    rw [isMaxKeywordKey_iff]
    intro k
    rw [keywordCount_eq_card, keywordCount_eq_card]
    fin_cases k <;> decide
  have hdec : IsMultiBitDecision δ keyset tokens 0 :=
    isMultiBitDecision_of_isMaxKeywordKey δ keyset tokens hmax
  have huniq : ∀ k : Fin 4, IsMultiBitDecision δ keyset tokens k → k = 0 := by
    intro k hk
    have hmaxk : IsMaxKeywordKey keyset tokens k :=
      (isMultiBitDecision_iff_isMaxKeywordKey (by norm_num [δ]) (by norm_num [δ])
        keyset tokens k).mp hk
    have hle := (isMaxKeywordKey_iff keyset tokens k).mp hmaxk 0
    rw [keywordCount_eq_card, keywordCount_eq_card] at hle
    fin_cases k
    · rfl
    · simp only [keyset, tokens] at hle; exact absurd hle (by decide)
    · simp only [keyset, tokens] at hle; exact absurd hle (by decide)
    · simp only [keyset, tokens] at hle; exact absurd hle (by decide)
  exact ⟨hcap, hratios, hdec, huniq⟩

/-- Concrete non-degenerate end-to-end multimodal audiovisual pipeline witness demonstrating
that a hybrid face-swap + resampling + voice-cloning attack strictly alters both video and audio
streams (`hybridAttack stego ≠ stego`) while leaving both zero-bit and multi-bit steganographic
decoding strictly invariant (`main.tex:130, 331`). -/
theorem concrete_pipeline_hybrid_attack_witness :
    let δ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let keyset : Fin 4 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {1, 3}, {2, 3}]
    let p : MultimodalPipeline ((ℕ × List ℕ) × (ℕ × List (Fin 4)))
        (ℕ × List ℕ) (ℕ × List (Fin 4)) (Fin 4) (Fin 4) :=
      { demux := id
        stt := Prod.snd
        gen := fun ts k ↦ ts.map fun w ↦ if w ∈ keyset k then w else 0
        tts := fun ts a ↦ (a.1, ts)
        sync := fun v a ↦ (v.1, v.2 ++ [a.2.length])
        mux := Prod.mk }
    let cover : (ℕ × List ℕ) × (ℕ × List (Fin 4)) := ((7, [100, 200]), (42, [0, 1, 2, 0, 1, 3]))
    let stego := encodeContainer p cover 0
    let hybridAttack : ((ℕ × List ℕ) × (ℕ × List (Fin 4))) →
        ((ℕ × List ℕ) × (ℕ × List (Fin 4))) :=
      fun ⟨⟨faceId, pixels⟩, ⟨voiceId, speech⟩⟩ ↦
        ⟨⟨faceId + 1, pixels.map (· / 2)⟩, ⟨voiceId + 1, speech⟩⟩
    hybridAttack stego ≠ stego ∧
      ZeroBitContainerDetected p δ (3 / 100) (keyset 0) (hybridAttack stego) ∧
      IsMultiBitContainerDecision p δ keyset (hybridAttack stego) 0 := by
  intro δ keyset p cover stego hybridAttack
  have hdemux : ∀ v a, p.demux (p.mux v a) = (v, a) := fun _ _ ↦ rfl
  have hstt : ∀ t a, p.stt (p.tts t a) = t := fun _ _ ↦ rfl
  have hatt : ∀ c, decodeTranscript p (hybridAttack c) = decodeTranscript p c := by
    intro c
    simp only [decodeTranscript_eq]
    rfl
  have hne : hybridAttack stego ≠ stego := by
    intro h
    have hface := congrArg (fun x ↦ x.1.1) h
    dsimp only [hybridAttack, stego] at hface
    rw [encodeContainer_eq] at hface
    dsimp only [p, cover] at hface
    omega
  have hzero : ZeroBitContainerDetected p δ (3 / 100) (keyset 0) (hybridAttack stego) := by
    rw [zeroBitContainerDetected_encodeContainer_attack p hdemux hstt hybridAttack hatt]
    have hcount :
        listKeywordCount (p.gen (p.stt (p.demux cover).2) 0) (keyset 0) =
          (p.gen (p.stt (p.demux cover).2) 0).length := by
      rw [listKeywordCount_eq_length_filter]
      decide
    rw [zeroBitDetected_iff, hcount, binomialSF_self]
    norm_num
  have hmulti : IsMultiBitContainerDecision p δ keyset (hybridAttack stego) 0 := by
    rw [isMultiBitContainerDecision_encodeContainer_attack p hdemux hstt hybridAttack hatt]
    dsimp only
    intro k'
    apply binomialSF_antitone
    rw [listKeywordCount_eq_length_filter, listKeywordCount_eq_length_filter]
    fin_cases k' <;> decide
  exact ⟨hne, hzero, hmulti⟩

end Papers.arxiv_2502_18547

end
