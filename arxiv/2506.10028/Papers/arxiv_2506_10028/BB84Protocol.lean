module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Vasavi Venkata Lakshmi, Ziaul Haque
   Choudhury, "Secure Data Access in Cloud Environments Using Quantum Cryptography",
   arXiv:2506.10028, https://arxiv.org/abs/2506.10028. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2506_10028.QuantumFoundations
import Mathlib.Topology.Order.IntermediateValue

/-!
# BB84 Sifting, Eavesdropping Detection, and QBER Threshold (`arXiv:2506.10028` §3.4, §3.8–4.5)

This module formalizes the BB84 quantum key distribution protocol mechanics, worked example,
eavesdropping detection analysis, and theoretical efficiency / QBER tolerance from Sections 3.4,
3.8, 3.9, and 4.2–4.5 of S. Vasavi Venkata Lakshmi and Ziaul Haque Choudhury, *Secure Data Access
in Cloud Environments Using Quantum Cryptography* (`arXiv:2506.10028`).

## Main definitions

* `Papers.arxiv_2506_10028.matchedIndices`, `Papers.arxiv_2506_10028.siftBits`: public basis
  comparison and key sifting (§3.9).
* `Papers.arxiv_2506_10028.expectedSiftedLength`: expected sifted key length across all `4^N`
  equiprobable basis-pair assignments (§4.5 Table).
* `Papers.arxiv_2506_10028.table2AliceBits`, `table2AliceBases`, `table2BobBases`,
  `table2BobBits`: the 8-photon BB84 worked transcript from Table 2 (§3.8).
* `Papers.arxiv_2506_10028.interceptResendProb`, `interceptResendErrorProb`,
  `eavesdropDetectProb`: single-photon intercept–resend channel transition probabilities, QBER, and
  multi-bit eavesdropping detection probability (§3.8–3.9, §4.2–4.3).
* `Papers.arxiv_2506_10028.binaryEntropyBits`, `Papers.arxiv_2506_10028.shorPreskillKeyRate`:
  binary Shannon entropy in bits and the Shor–Preskill asymptotic secret key rate `1 - 2 h₂(Q)`
  (§4.5 Performance Metrics Comparison Table).

## Main results

* `Papers.arxiv_2506_10028.expectedSiftedLength_eq` and
  `Papers.arxiv_2506_10028.siftingEfficiency_eq_half`: exact `50%` theoretical BB84 sifting
  efficiency (§4.5 Table).
* `Papers.arxiv_2506_10028.table2_matched_count`, `table2_bob_outcomes_positive_prob`, and
  `table2_sifted_key`: complete verification of Table 2 (5 of 8 bits kept, yielding `[1,1,0,1,0]`,
  §3.8).
* `Papers.arxiv_2506_10028.interceptResend_qber_eq_quarter`: universal `25%` sifted QBER under
  intercept–resend eavesdropping, independent of Eve's basis choice or Alice's bit (§3.8–3.9, §4.2).
* `Papers.arxiv_2506_10028.tendsto_eavesdropDetectProb`,
  `eavesdropDetectProb_ge_mitm_benchmark`, and `eavesdropDetectProb_ge_eavesdrop_benchmark`:
  `1 - (3/4)^m → 1`, surpassing `98.7%` at `m ≥ 16` and `99.5%` at `m ≥ 19` (§4.2–4.3).
* `Papers.arxiv_2506_10028.shorPreskillKeyRate_pos_of_le_eleven_percent`,
  `shorPreskillKeyRate_at_quarter_neg`, and `existsUnique_shorPreskill_threshold`: rigorous proof
  of the `11%` QBER error-tolerance threshold `11/100 < Q_crit < 1/9` (§4.5 Table).
-/

public section

namespace Papers.arxiv_2506_10028

open Finset Filter Cslib.Quantum Cslib.Probability.PMF
open scoped Topology

/-! ### Public basis comparison and key sifting (§3.4, §3.8, §3.9) -/

/-- The finite set of photon rounds where Alice and Bob chose the same polarization basis
(`arXiv:2506.10028` §3.9, `paper.md:162`). -/
def matchedIndices {N : ℕ} (bA bB : Fin N → BB84Basis) : Finset (Fin N) :=
  univ.filter fun i => bA i = bB i

/-- Membership in `matchedIndices bA bB` holds iff Alice and Bob chose identical bases at `i`. -/
@[simp]
theorem mem_matchedIndices {N : ℕ} {bA bB : Fin N → BB84Basis} {i : Fin N} :
    i ∈ matchedIndices bA bB ↔ bA i = bB i := by
  simp [matchedIndices]

/-- Public basis sifting: retain the classical bits at indices where Alice and Bob chose matching
bases, in transmission order (`arXiv:2506.10028` §3.9). -/
def siftBits {N : ℕ} (bA bB : Fin N → BB84Basis) (bits : Fin N → Bool) : List Bool :=
  ((List.finRange N).filter fun i => decide (bA i = bB i)).map bits

/-- The sifted bit list has length equal to the number of matched basis positions. -/
theorem siftBits_length {N : ℕ} (bA bB : Fin N → BB84Basis) (bits : Fin N → Bool) :
    (siftBits bA bB bits).length = (matchedIndices bA bB).card := by
  have hnd : ((List.finRange N).filter fun i => decide (bA i = bB i)).Nodup :=
    (List.nodup_finRange N).filter _
  rw [siftBits, List.length_map, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [matchedIndices]

/-- Noiseless key agreement on sifted bits (`arXiv:2506.10028` §3.8–3.9): if Bob's outcomes agree
with Alice's bits on all matched-basis indices, Alice and Bob obtain identical sifted keys. -/
theorem siftBits_eq_of_eq_on_matched {N : ℕ} {bA bB : Fin N → BB84Basis}
    {x y : Fin N → Bool} (h : ∀ i ∈ matchedIndices bA bB, y i = x i) :
    siftBits bA bB y = siftBits bA bB x := by
  simp only [siftBits]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_filter] at hi
  exact h i (mem_filter.mpr ⟨mem_univ i, of_decide_eq_true hi.2⟩)

/-! ### Exact 50% theoretical sifting efficiency (§4.5 Performance Metrics Table) -/

/-- In a single round, 2 of the 4 ordered basis pairs `(bA, bB)` match. -/
theorem card_basisMatch_single :
    (univ.filter fun p : BB84Basis × BB84Basis => p.1 = p.2).card = 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp [card_bb84Basis]

/-- Under independent uniform basis choices, Alice and Bob match bases in a single round with
probability `1 / 2` (`arXiv:2506.10028` §4.5 Table, `paper.md:234`). -/
theorem singleRound_basisMatch_prob :
    ((univ.filter fun p : BB84Basis × BB84Basis => p.1 = p.2).card : ℝ) /
      (Fintype.card (BB84Basis × BB84Basis) : ℝ) = 1 / 2 := by
  rw [card_basisMatch_single, Fintype.card_prod, card_bb84Basis]
  norm_num

/-- Expected sifted key length over `N` independent uniformly random BB84 basis pairs
`(bA, bB) ∈ BB84Basis^N × BB84Basis^N` (`arXiv:2506.10028` §4.5 Table). -/
noncomputable def expectedSiftedLength (N : ℕ) : ℝ :=
  (∑ p : (Fin N → BB84Basis) × (Fin N → BB84Basis),
    ((matchedIndices p.1 p.2).card : ℝ)) /
  (Fintype.card ((Fin N → BB84Basis) × (Fin N → BB84Basis)) : ℝ)

private lemma card_basisPairs_match_at (N : ℕ) (i : Fin N) :
    2 * (univ.filter fun p : (Fin N → BB84Basis) × (Fin N → BB84Basis) => p.1 i = p.2 i).card =
      Fintype.card ((Fin N → BB84Basis) × (Fin N → BB84Basis)) := by
  let S := univ.filter fun p : (Fin N → BB84Basis) × (Fin N → BB84Basis) => p.1 i = p.2 i
  let T := univ.filter fun p : (Fin N → BB84Basis) × (Fin N → BB84Basis) => p.1 i ≠ p.2 i
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun p _ => (p.1, Function.update p.2 i (p.2 i).other)) ?_ ?_ ?_
    · intro p hp
      simp only [S, T, mem_filter, mem_univ, true_and, Function.update_self] at hp ⊢
      rw [hp]
      exact (BB84Basis.other_ne _).symm
    · intro p₁ _ p₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      refine Prod.ext h1 (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        have hval := congrFun h2 j
        simp only [Function.update_self] at hval
        have := congrArg BB84Basis.other hval
        simpa using this
      · have hval := congrFun h2 j
        simpa [Function.update_of_ne hj] using hval
    · intro q hq
      refine ⟨(q.1, Function.update q.2 i (q.2 i).other), ?_, ?_⟩
      · simp only [S, T, mem_filter, mem_univ, true_and, Function.update_self] at hq ⊢
        exact BB84Basis.eq_other_of_ne hq
      · refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, mem_filter, mem_univ, true_and] at hpS hpT
    exact hpT hpS
  have hunion_eq : S ∪ T = univ := by
    ext p
    simp only [S, T, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em (p.1 i = p.2 i)
  have hunion : S.card + T.card = Fintype.card ((Fin N → BB84Basis) × (Fin N → BB84Basis)) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion_eq, Finset.card_univ]
  change 2 * S.card = _
  omega

/-- Exact expected sifted key length over `N` photons is `N / 2` (`arXiv:2506.10028` §4.5 Table,
`paper.md:234`). -/
theorem expectedSiftedLength_eq (N : ℕ) : expectedSiftedLength N = (N : ℝ) / 2 := by
  have hcard_pos : (0 : ℝ) < Fintype.card ((Fin N → BB84Basis) × (Fin N → BB84Basis)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_bb84Basis]
    positivity
  have hsum : ∑ p : (Fin N → BB84Basis) × (Fin N → BB84Basis),
      ((matchedIndices p.1 p.2).card : ℝ) =
      ((N : ℝ) / 2) * (Fintype.card ((Fin N → BB84Basis) × (Fin N → BB84Basis)) : ℝ) := by
    have hrew : ∀ p : (Fin N → BB84Basis) × (Fin N → BB84Basis),
        ((matchedIndices p.1 p.2).card : ℝ) =
          ∑ i : Fin N, if p.1 i = p.2 i then (1 : ℝ) else 0 := by
      intro p
      simp [matchedIndices]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin N,
        (∑ p : (Fin N → BB84Basis) × (Fin N → BB84Basis),
          if p.1 i = p.2 i then (1 : ℝ) else 0) =
          (Fintype.card ((Fin N → BB84Basis) × (Fin N → BB84Basis)) : ℝ) / 2 := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 := card_basisPairs_match_at N i
      have h2r : (2 : ℝ) *
          ((univ.filter fun p : (Fin N → BB84Basis) × (Fin N → BB84Basis) => p.1 i = p.2 i).card :
            ℝ) = (Fintype.card ((Fin N → BB84Basis) × (Fin N → BB84Basis)) : ℝ) := by
        exact_mod_cast h2
      linarith
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [expectedSiftedLength, hsum, mul_div_cancel_right₀ _ (ne_of_gt hcard_pos)]

/-- Theoretical BB84 sifting efficiency equals `50%` (`1 / 2`) for every positive photon count `N`
(`arXiv:2506.10028` §4.5 Table, `paper.md:234`). -/
theorem siftingEfficiency_eq_half {N : ℕ} (hN : 0 < N) :
    expectedSiftedLength N / (N : ℝ) = 1 / 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [expectedSiftedLength_eq]
  field_simp

/-! ### Table 2 worked 8-photon BB84 example (§3.8, `paper.md:143-158`) -/

/-- Alice's 8 classical bits in Table 2 (`arXiv:2506.10028` §3.8): `[0, 1, 1, 0, 0, 1, 0, 0]`. -/
def table2AliceBits : Fin 8 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false
  | ⟨5, _⟩ => true
  | ⟨6, _⟩ => false
  | ⟨7, _⟩ => false

/-- Alice's 8 polarization bases in Table 2 (`arXiv:2506.10028` §3.8):
`[+, ×, +, ×, +, ×, +, ×]`. -/
def table2AliceBases : Fin 8 → BB84Basis
  | ⟨0, _⟩ => .rectilinear
  | ⟨1, _⟩ => .diagonal
  | ⟨2, _⟩ => .rectilinear
  | ⟨3, _⟩ => .diagonal
  | ⟨4, _⟩ => .rectilinear
  | ⟨5, _⟩ => .diagonal
  | ⟨6, _⟩ => .rectilinear
  | ⟨7, _⟩ => .diagonal

/-- Bob's 8 measurement bases in Table 2 (`arXiv:2506.10028` §3.8):
`[×, ×, +, +, +, ×, ×, ×]`. -/
def table2BobBases : Fin 8 → BB84Basis
  | ⟨0, _⟩ => .diagonal
  | ⟨1, _⟩ => .diagonal
  | ⟨2, _⟩ => .rectilinear
  | ⟨3, _⟩ => .rectilinear
  | ⟨4, _⟩ => .rectilinear
  | ⟨5, _⟩ => .diagonal
  | ⟨6, _⟩ => .diagonal
  | ⟨7, _⟩ => .diagonal

/-- Bob's 8 recorded measurement outcomes in Table 2 (`arXiv:2506.10028` §3.8):
`[1, 1, 1, 1, 0, 1, 0, 0]`. -/
def table2BobBits : Fin 8 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true
  | ⟨4, _⟩ => false
  | ⟨5, _⟩ => true
  | ⟨6, _⟩ => false
  | ⟨7, _⟩ => false

/-- In Table 2, Alice and Bob match bases on exactly 5 of the 8 photons (photons 2, 3, 5, 6, 8). -/
theorem table2_matched_count : (matchedIndices table2AliceBases table2BobBases).card = 5 := by
  decide

/-- Every single measurement outcome recorded in Table 2 occurs with strictly positive Born
probability (`1` on the 5 matched photons, `1/2` on the 3 mismatched photons). -/
theorem table2_bob_outcomes_positive_prob (i : Fin 8) :
    0 < (bb84POVM (table2BobBases i)).prob
      (bb84State (table2AliceBases i) (table2AliceBits i)) (table2BobBits i) := by
  fin_cases i
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_diff (by decide)]; norm_num
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_same]; norm_num
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_same]; norm_num
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_diff (by decide)]; norm_num
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_same]; norm_num
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_same]; norm_num
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_diff (by decide)]; norm_num
  · rw [table2BobBases, table2AliceBases, table2AliceBits, table2BobBits,
      bb84POVM_prob_same]; norm_num

/-- Sifting Table 2 produces the identical 5-bit final key `[1, 1, 0, 1, 0]` at both Alice's and
Bob's ends (`arXiv:2506.10028` §3.8, `paper.md:148-156`). -/
theorem table2_sifted_key :
    siftBits table2AliceBases table2BobBases table2AliceBits = [true, true, false, true, false] ∧
    siftBits table2AliceBases table2BobBases table2BobBits = [true, true, false, true, false] := by
  decide

/-- On every matched-basis photon in Table 2, Bob's measurement outcome equals Alice's bit. -/
theorem table2_bob_eq_alice_on_matched :
    ∀ i ∈ matchedIndices table2AliceBases table2BobBases,
      table2BobBits i = table2AliceBits i := by
  intro i hi
  rw [mem_matchedIndices] at hi
  fin_cases i <;> first | rfl | exact absurd hi (by decide)

/-! ### Intercept–resend eavesdropping, 25% QBER, and detection convergence (§3.8–3.9, §4.2–4.3) -/

/-- Single-photon intercept–resend transition probability: Alice prepares `bb84State bA x`, Eve
measures in basis `bE` and re-sends the collapsed state `bb84State bE z`, and Bob measures in
basis `bB`, obtaining outcome `y` (`arXiv:2506.10028` §3.8–3.9, §4.2–4.3). -/
noncomputable def interceptResendProb (bA bE bB : BB84Basis) (x y : Bool) : ℝ :=
  ∑ z : Bool, (bb84POVM bE).prob (bb84State bA x) z * (bb84POVM bB).prob (bb84State bE z) y

/-- When Eve guesses the same basis as Alice and Bob (`bE = bA = bB`), she causes no disturbance. -/
theorem interceptResendProb_same_eve (b : BB84Basis) (x y : Bool) :
    interceptResendProb b b b x y = if y = x then 1 else 0 := by
  simp only [interceptResendProb, bb84POVM_prob_same, Fintype.sum_bool]
  cases x <;> cases y <;> simp

/-- When Eve chooses the opposite basis from Alice and Bob (`bE ≠ bA = bB`), Bob's measurement
becomes uniformly random (`1/2` error probability, `arXiv:2506.10028` §3.8, §4.2). -/
theorem interceptResendProb_diff_eve {b bE : BB84Basis} (h : b ≠ bE) (x y : Bool) :
    interceptResendProb b bE b x y = 1 / 2 := by
  simp only [interceptResendProb, bb84POVM_prob_diff h, bb84POVM_prob_diff h.symm,
    Fintype.sum_bool]
  norm_num

/-- Conditional bit-error probability on a sifted round (`bA = bB`) under intercept–resend by Eve
using basis `bE`. -/
noncomputable def interceptResendErrorProb (bA bE : BB84Basis) (x : Bool) : ℝ :=
  interceptResendProb bA bE bA x (!x)

/-- Explicit sifted error probability: `0` if Eve matched Alice's basis, `1/2` if she mismatched. -/
theorem interceptResendErrorProb_eq (bA bE : BB84Basis) (x : Bool) :
    interceptResendErrorProb bA bE x = if bE = bA then 0 else 1 / 2 := by
  rw [interceptResendErrorProb]
  by_cases h : bE = bA
  · subst h
    rw [interceptResendProb_same_eve]
    cases x <;> simp
  · rw [interceptResendProb_diff_eve (Ne.symm h)]
    simp only [h, ↓reduceIte]

/-- Universal BB84 intercept–resend QBER (`arXiv:2506.10028` §3.8–3.9, §4.2): averaging over
Alice's uniformly chosen basis `bA ∈ {+, ×}`, any intercept–resend eavesdropper induces an exact
`25%` (`1 / 4`) quantum bit error rate on sifted bits, independent of Eve's basis `bE` and Alice's
bit `x`. -/
theorem interceptResend_qber_eq_quarter (bE : BB84Basis) (x : Bool) :
    (1 / 2 : ℝ) * ∑ bA : BB84Basis, interceptResendErrorProb bA bE x = 1 / 4 := by
  rw [sum_bb84Basis]
  simp only [interceptResendErrorProb_eq]
  cases bE <;> norm_num

/-- An eavesdropper intercepting a fraction `f` of transmitted photons induces sifted QBER `f / 4`.
-/
theorem partialIntercept_qber (f : ℝ) (bE : BB84Basis) (x : Bool) :
    f * ((1 / 2 : ℝ) * ∑ bA : BB84Basis, interceptResendErrorProb bA bE x) = f / 4 := by
  rw [interceptResend_qber_eq_quarter]
  ring

/-- Probability of detecting a full intercept–resend eavesdropper after publicly comparing `m`
independent sifted check bits (`1 - (3/4)^m`, `arXiv:2506.10028` §3.9, §4.2–4.3). -/
noncomputable def eavesdropDetectProb (m : ℕ) : ℝ :=
  1 - (3 / 4 : ℝ) ^ m

/-- Eavesdropping detection probability is monotone nondecreasing in check-bit count `m`. -/
theorem eavesdropDetectProb_mono : Monotone eavesdropDetectProb := by
  intro m n hmn
  simp only [eavesdropDetectProb]
  have hpow : (3 / 4 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  linarith

/-- As the number of sifted check bits grows, the intercept–resend detection probability converges
exponentially to `1` (`arXiv:2506.10028` §3.9, §4.2). -/
theorem tendsto_eavesdropDetectProb : Tendsto eavesdropDetectProb atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ => (3 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : Tendsto (fun m : ℕ => (1 : ℝ) - (3 / 4 : ℝ) ^ m) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at hsub
  exact hsub

/-- Quantitative threshold matching §4.3 (`98.7%` MITM detection): `m ≥ 16` check bits yield
detection probability at least `98.7%`. -/
theorem eavesdropDetectProb_ge_mitm_benchmark {m : ℕ} (hm : 16 ≤ m) :
    (987 / 1000 : ℝ) ≤ eavesdropDetectProb m := by
  have h16 : (987 / 1000 : ℝ) ≤ eavesdropDetectProb 16 := by
    simp only [eavesdropDetectProb]
    norm_num
  exact le_trans h16 (eavesdropDetectProb_mono hm)

/-- Quantitative threshold matching §4.2 (`99.5%` eavesdropping detection): `m ≥ 19` check bits
yield detection probability at least `99.5%`. -/
theorem eavesdropDetectProb_ge_eavesdrop_benchmark {m : ℕ} (hm : 19 ≤ m) :
    (995 / 1000 : ℝ) ≤ eavesdropDetectProb m := by
  have h19 : (995 / 1000 : ℝ) ≤ eavesdropDetectProb 19 := by
    simp only [eavesdropDetectProb]
    norm_num
  exact le_trans h19 (eavesdropDetectProb_mono hm)

/-! ### Shor–Preskill 11% QBER error-tolerance threshold (§4.5 Performance Metrics Table) -/

/-- Binary Shannon entropy in bits `h₂(p) = binEntropy(p) / log 2`, built on Mathlib's
`Real.binEntropy`. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Shor–Preskill asymptotic secret key rate `r(q) = 1 - 2 h₂(q)` per sifted bit for symmetric
bit/phase error rate `q ∈ [0, 1/2]` (`arXiv:2506.10028` §4.5 Table, `paper.md:235`: "Error
Tolerance: Up to 11% QBER"). -/
noncomputable def shorPreskillKeyRate (q : ℝ) : ℝ :=
  1 - 2 * binaryEntropyBits q

/-- At zero QBER, the asymptotic secret key rate is `1`. -/
theorem shorPreskillKeyRate_zero : shorPreskillKeyRate 0 = 1 := by
  simp [shorPreskillKeyRate, binaryEntropyBits, Real.binEntropy_zero]

/-- At `50%` QBER (`q = 1/2`), the Shor–Preskill key rate is `-1`. -/
theorem shorPreskillKeyRate_half : shorPreskillKeyRate (1 / 2) = -1 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp only [shorPreskillKeyRate, binaryEntropyBits, one_div, Real.binEntropy_two_inv]
  rw [div_self hlog2]
  norm_num

/-- `shorPreskillKeyRate` is continuous everywhere on `ℝ`. -/
theorem continuous_shorPreskillKeyRate : Continuous shorPreskillKeyRate := by
  unfold shorPreskillKeyRate binaryEntropyBits
  exact continuous_const.sub (continuous_const.mul (Real.binEntropy_continuous.div_const _))

/-- `shorPreskillKeyRate` is strictly decreasing on `[0, 1/2]`. -/
theorem shorPreskillKeyRate_strictAntiOn :
    StrictAntiOn shorPreskillKeyRate (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : a ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using ha
  have hb' : b ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hb
  have hent : Real.binEntropy a < Real.binEntropy b :=
    Real.binEntropy_strictMonoOn ha' hb' hab
  have hdiv : binaryEntropyBits a < binaryEntropyBits b :=
    div_lt_div_of_pos_right hent hlog2
  simp only [shorPreskillKeyRate]
  linarith

/-- At `Q = 11%` (`11 / 100`), the Shor–Preskill secret key rate is strictly positive
(`arXiv:2506.10028` §4.5 Table, `paper.md:235`). -/
theorem shorPreskillKeyRate_at_eleven_percent_pos :
    0 < shorPreskillKeyRate (11 / 100) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod : (1 : ℝ) < (2 : ℝ) ^ 50 * (11 / 100 : ℝ) ^ 11 * (89 / 100 : ℝ) ^ 89 := by
    norm_num
  have hlog_pos : 0 < Real.log ((2 : ℝ) ^ 50 * (11 / 100 : ℝ) ^ 11 * (89 / 100 : ℝ) ^ 89) :=
    Real.log_pos hprod
  have hlog_expand :
      Real.log ((2 : ℝ) ^ 50 * (11 / 100 : ℝ) ^ 11 * (89 / 100 : ℝ) ^ 89) =
        50 * Real.log 2 + 11 * Real.log (11 / 100) + 89 * Real.log (89 / 100) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  have hent_lt : Real.binEntropy (11 / 100) < Real.log 2 / 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have h89 : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
    rw [h89]
    linarith [hlog_pos, hlog_expand]
  have hbits : binaryEntropyBits (11 / 100) < 1 / 2 := by
    rw [binaryEntropyBits, div_lt_iff₀ hlog2]
    linarith
  simp only [shorPreskillKeyRate]
  linarith

/-- At `Q = 1/9 ≈ 11.11%`, the Shor–Preskill secret key rate is already strictly negative. -/
theorem shorPreskillKeyRate_at_one_ninth_neg :
    shorPreskillKeyRate (1 / 9) < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod : (2 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ 2 * (8 / 9 : ℝ) ^ 16 < 1 := by
    norm_num
  have hlog_neg : Real.log ((2 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ 2 * (8 / 9 : ℝ) ^ 16) < 0 :=
    Real.log_neg (by positivity) hprod
  have hlog_expand :
      Real.log ((2 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ 2 * (8 / 9 : ℝ) ^ 16) =
        9 * Real.log 2 + 2 * Real.log (1 / 9) + 16 * Real.log (8 / 9) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  have hent_gt : Real.log 2 / 2 < Real.binEntropy (1 / 9) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have h89 : (1 : ℝ) - 1 / 9 = 8 / 9 := by norm_num
    rw [h89]
    linarith [hlog_neg, hlog_expand]
  have hbits : 1 / 2 < binaryEntropyBits (1 / 9) := by
    rw [binaryEntropyBits, lt_div_iff₀ hlog2]
    linarith
  simp only [shorPreskillKeyRate]
  linarith

/-- Reliable asymptotic key extraction holds for every QBER up to `11%` (`arXiv:2506.10028` §4.5
Performance Metrics Table, `paper.md:235`). -/
theorem shorPreskillKeyRate_pos_of_le_eleven_percent {q : ℝ} (hq0 : 0 ≤ q) (hq11 : q ≤ 11 / 100) :
    0 < shorPreskillKeyRate q := by
  rcases lt_or_eq_of_le hq11 with hlt | rfl
  · have hanti := shorPreskillKeyRate_strictAntiOn ⟨hq0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt
    linarith [shorPreskillKeyRate_at_eleven_percent_pos]
  · exact shorPreskillKeyRate_at_eleven_percent_pos

/-- Full intercept–resend eavesdropping (`Q = 1/4 = 25%`) exceeds the Shor–Preskill threshold and
yields strictly negative asymptotic key rate (`arXiv:2506.10028` §3.9, §4.2, §4.5). -/
theorem shorPreskillKeyRate_at_quarter_neg : shorPreskillKeyRate (1 / 4) < 0 := by
  have hanti := shorPreskillKeyRate_strictAntiOn (a := 1 / 9) (b := 1 / 4)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  linarith [shorPreskillKeyRate_at_one_ninth_neg]

/-- Existence and uniqueness of the Shor–Preskill QBER threshold `Q_crit ∈ (11/100, 1/9)`
(`11.0% < Q_crit < 11.12%`) where `shorPreskillKeyRate Q_crit = 0`. -/
theorem existsUnique_shorPreskill_threshold :
    ∃! q : ℝ, q ∈ Set.Ioo (11 / 100 : ℝ) (1 / 9) ∧ shorPreskillKeyRate q = 0 := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (shorPreskillKeyRate (1 / 9))
      (shorPreskillKeyRate (11 / 100)) :=
    ⟨shorPreskillKeyRate_at_one_ninth_neg, shorPreskillKeyRate_at_eleven_percent_pos⟩
  obtain ⟨q, hq_mem, hq_zero⟩ := intermediate_value_Ioo' (by norm_num : (11 / 100 : ℝ) ≤ 1 / 9)
    continuous_shorPreskillKeyRate.continuousOn hzero
  refine ⟨q, ⟨hq_mem, hq_zero⟩, ?_⟩
  rintro q' ⟨hq'_mem, hq'_zero⟩
  by_contra hne
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hq_mem.1], by linarith [hq_mem.2]⟩
  have hq'_Icc : q' ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hq'_mem.1], by linarith [hq'_mem.2]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hq'_zero.trans hq_zero.symm)
      (ne_of_gt (shorPreskillKeyRate_strictAntiOn hq'_Icc hq_Icc hlt))
  · exact absurd (hq_zero.trans hq'_zero.symm)
      (ne_of_gt (shorPreskillKeyRate_strictAntiOn hq_Icc hq'_Icc hgt))

end Papers.arxiv_2506_10028
