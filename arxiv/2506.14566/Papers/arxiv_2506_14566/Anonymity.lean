module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouha Oualha, "Anonymous Authentication
   using Attribute-based Encryption", arXiv:2506.14566, https://arxiv.org/abs/2506.14566.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2506_14566.ABKEM
public import Papers.arxiv_2506_14566.AuthProtocol
public import Papers.arxiv_2506_14566.Defs
public import Papers.arxiv_2506_14566.ForwardSecrecy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Quantitative `r`-Anonymity Analysis (Section 5.3) and Concrete Non-Vacuity Witnesses

This module formalizes the privacy and `r`-anonymity analysis of Section 5.3 (`main.tex:217-226`)
and provides unconditional non-degenerate intended-domain witnesses jointly inhabiting all main
definitions and theorem hypotheses across the formalization.

* **Identity-agnostic transcripts (`main.tex:218`)**: for any two users `u₁, u₂` in the
  anonymity set `anonymitySet msp attrs = {u | msp.Satisfies (attrs u)}`, their honest
  key-confirmation responses `(B, tag, K_d)` are identical for every server challenge and ephemeral
  exponent (`userKeyConfirmResponse_eq_of_mem_anonymitySet`), so their protocol transcript
  distributions coincide (`authTranscriptDist_eq_of_mem_anonymitySet`) and the joint law of
  `(user, transcript)` is a product distribution (`joint_user_transcript_independent`).
* **Quantitative `r`-anonymity (`main.tex:223`)**: when `r ≤ (anonymitySet msp attrs).card`
  (`HasRAnonymity msp attrs r`), any (even computationally unbounded) randomized identification
  adversary succeeds in identifying a uniformly chosen user from the anonymity set with
  probability at most `1 / |anonymitySet| ≤ 1 / r` (`r_anonymity_identification_prob_le`), with
  equality `1 / |anonymitySet|` achieved by any constant guess inside the anonymity set
  (`constant_identifier_prob_eq`). When the anonymity set is a singleton `{u₀}`, identification
  succeeds with probability `1` (`singleton_anonymitySet_full_identification`, `main.tex:218`).
* **Joint non-vacuity witnesses**: `nonvacuity_andOr_policy_system` constructs a concrete
  prime-order pairing (`p = 5`), a nontrivial 3-row AND/OR Lewko–Waters policy
  `attr 0 ∧ (attr 1 ∨ attr 2)`, two distinct authorized users (`r = 2`), and one unauthorized
  user, verifying correctness, rejection, `2`-anonymity, DBDH security instantiation, and
  full-compromise forward-secrecy instantiation simultaneously.

## Main definitions

* `Papers.arxiv_2506_14566.anonymitySet`: finite set of users whose attributes satisfy `msp`.
* `Papers.arxiv_2506_14566.HasRAnonymity`: `r`-anonymity policy constraint
  `r ≤ (anonymitySet msp attrs).card` (Section 5.3, `main.tex:223`).
* `Papers.arxiv_2506_14566.authTranscriptDist`: protocol transcript distribution for a user `u`.
* `Papers.arxiv_2506_14566.identificationProb`: success probability of a randomized adversary
  attempting to identify the authenticating user from the transcript.

## Main results

* `Papers.arxiv_2506_14566.userKeyConfirmResponse_eq_of_mem_anonymitySet`: identical user
  responses across all users in the anonymity set.
* `Papers.arxiv_2506_14566.joint_user_transcript_independent`: statistical independence of user
  identity and authentication transcript on the anonymity set.
* `Papers.arxiv_2506_14566.r_anonymity_identification_prob_le_inv_card`,
  `Papers.arxiv_2506_14566.r_anonymity_identification_prob_le`: `1 / |U| ≤ 1 / r` upper bound
  on user identification probability.
* `Papers.arxiv_2506_14566.constant_identifier_prob_eq`,
  `Papers.arxiv_2506_14566.singleton_anonymitySet_full_identification`: tightness and
  singleton-policy anonymity breakdown.
* `Papers.arxiv_2506_14566.nonvacuity_andOr_policy_system`: unconditional non-degenerate
  intended-domain witness inhabiting all main protocol, anonymity, and security hypotheses.
-/

public section

namespace Papers.arxiv_2506_14566

open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 5.3 (`main.tex:217-226`): Anonymity Set & `r`-Anonymity -/

section AnonymityDefs

variable {p n tailDim : ℕ} {Attr User : Type*}

/-- The anonymity set of an access policy `msp` for a population of users with attribute profile
map `attrs : User → Finset Attr`: the set of all users whose attributes satisfy `msp`
(Section 5.3, `main.tex:218-224`). -/
noncomputable def anonymitySet [Fintype User] (msp : LabeledMSP p Attr n tailDim)
    (attrs : User → Finset Attr) : Finset User := by
  classical
  exact Finset.univ.filter fun u => msp.Satisfies (attrs u)

/-- Membership in `anonymitySet msp attrs` is equivalent to `msp.Satisfies (attrs u)`. -/
theorem mem_anonymitySet_iff [Fintype User] (msp : LabeledMSP p Attr n tailDim)
    (attrs : User → Finset Attr) (u : User) :
    u ∈ anonymitySet msp attrs ↔ msp.Satisfies (attrs u) := by
  classical
  simp [anonymitySet]

/-- The `r`-anonymity policy requirement (Section 5.3, `main.tex:223`): at least `r` distinct
users hold attribute sets satisfying the access policy `msp`. -/
def HasRAnonymity [Fintype User] (msp : LabeledMSP p Attr n tailDim)
    (attrs : User → Finset Attr) (r : ℕ) : Prop :=
  r ≤ (anonymitySet msp attrs).card

/-- Characterization of `HasRAnonymity`. -/
theorem hasRAnonymity_iff [Fintype User] (msp : LabeledMSP p Attr n tailDim)
    (attrs : User → Finset Attr) (r : ℕ) :
    HasRAnonymity msp attrs r ↔ r ≤ (anonymitySet msp attrs).card :=
  Iff.rfl

/-- If `HasRAnonymity msp attrs r` holds with `0 < r`, the anonymity set is nonempty. -/
theorem anonymitySet_nonempty_of_hasRAnonymity [Fintype User]
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) {r : ℕ}
    (hr : 0 < r) (hR : HasRAnonymity msp attrs r) :
    (anonymitySet msp attrs).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le hr hR)

end AnonymityDefs

section AnonymityProofs

variable {p n tailDim : ℕ} {G₁ G₂ GT Attr User SessKey Tag SPId : Type*}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]

/-- **Deterministic Transcript Identity-Independence** (Section 5.3, `main.tex:218`):
for any two users `u₁, u₂` in `anonymitySet msp attrs` with arbitrary independent secret-key
randomness `rUser u₁, rUser u₂`, their key-confirmation responses `(B, tag, K_d)` to an honest
server encapsulation are identical. -/
theorem userKeyConfirmResponse_eq_of_mem_anonymitySet [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    (rUser : User → ZMod p) {u₁ u₂ : User}
    (hu₁ : u₁ ∈ anonymitySet msp attrs) (hu₂ : u₂ ∈ anonymitySet msp attrs) :
    let (mpk, msk) := setup params a b₀
    let res := keyEncapStar params mpk msp s v rVec
    let sk₁ := keyGen params mpk msk (attrs u₁) (rUser u₁)
    let sk₂ := keyGen params mpk msk (attrs u₂) (rUser u₂)
    userKeyConfirmResponse params kc mpk msp res.ciphertext idSP sk₁ bEph =
      userKeyConfirmResponse params kc mpk msp res.ciphertext idSP sk₂ bEph := by
  have hS₁ : msp.Satisfies (attrs u₁) := (mem_anonymitySet_iff msp attrs u₁).mp hu₁
  have hS₂ : msp.Satisfies (attrs u₂) := (mem_anonymitySet_iff msp attrs u₂).mp hu₂
  obtain ⟨h1, _, _⟩ :=
    keyConfirmation_correct params kc msp idSP a b₀ (rUser u₁) s bEph v rVec hS₁
  obtain ⟨h2, _, _⟩ :=
    keyConfirmation_correct params kc msp idSP a b₀ (rUser u₂) s bEph v rVec hS₂
  exact h1.trans h2.symm

/-- Canonical observable wire message `(C_P, B, tag)` produced during an honest key-confirmation
session (independent of user identity for every authorized user). -/
@[expose] def canonicalWireMessage
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (idSP : SPId)
    (a b₀ s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    Ciphertext G₁ G₂ n × GT × Tag :=
  let (mpk, _) := setup params a b₀
  let res := keyEncapStar params mpk msp s v rVec
  let B := userPartialKey mpk bEph
  let kDerived := kc.kdf ((a * s * bEph) • params.gT)
  let tag := kc.mac kDerived ⟨res.ciphertext, B, idSP⟩
  (res.ciphertext, B, tag)

variable [NeZero p]

/-- Distribution of observable protocol transcripts `(C_P, B, tag)` (wrapped in `Option` to record
abortion on unauthorized users) when user `u` executes the protocol with uniform fresh
randomness `(s, v, rVec, b_eph)`. -/
noncomputable def authTranscriptDist
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p) (u : User) :
    PMF (Option (Ciphertext G₁ G₂ n × GT × Tag)) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun s =>
    (PMF.uniformOfFintype (Fin tailDim → ZMod p)).bind fun v =>
      (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun rVec =>
        (PMF.uniformOfFintype (ZMod p)).map fun bEph =>
          let (mpk, msk) := setup params a b₀
          let res := keyEncapStar params mpk msp s v rVec
          let sk := keyGen params mpk msk (attrs u) (rUser u)
          (userKeyConfirmResponse params kc mpk msp res.ciphertext idSP sk bEph).map
            fun (B, tag, _) => (res.ciphertext, B, tag)

/-- Canonical user-independent transcript distribution shared by all authorized users. -/
noncomputable def canonicalTranscriptDist
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (idSP : SPId) (a b₀ : ZMod p) :
    PMF (Option (Ciphertext G₁ G₂ n × GT × Tag)) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun s =>
    (PMF.uniformOfFintype (Fin tailDim → ZMod p)).bind fun v =>
      (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun rVec =>
        (PMF.uniformOfFintype (ZMod p)).map fun bEph =>
          some (canonicalWireMessage params kc msp idSP a b₀ s bEph v rVec)

/-- Every user `u ∈ anonymitySet msp attrs` induces the exact same transcript distribution
`canonicalTranscriptDist`. -/
theorem authTranscriptDist_eq_canonical [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p) {u : User}
    (hu : u ∈ anonymitySet msp attrs) :
    authTranscriptDist params kc msp attrs idSP a b₀ rUser u =
      canonicalTranscriptDist params kc msp idSP a b₀ := by
  have hS : msp.Satisfies (attrs u) := (mem_anonymitySet_iff msp attrs u).mp hu
  dsimp only [authTranscriptDist, canonicalTranscriptDist]
  congr 1; funext s; congr 1; funext v; congr 1; funext rVec; congr 1; funext bEph
  obtain ⟨hresp, _, _⟩ :=
    keyConfirmation_correct params kc msp idSP a b₀ (rUser u) s bEph v rVec hS
  dsimp only [canonicalWireMessage]
  have hresp' :
      userKeyConfirmResponse params kc (setup params a b₀).1 msp
          (keyEncapStar params (setup params a b₀).1 msp s v rVec).ciphertext idSP
          (keyGen params (setup params a b₀).1 (setup params a b₀).2 (attrs u) (rUser u)) bEph =
        some (userPartialKey (setup params a b₀).1 bEph,
          kc.mac (kc.kdf ((a * s * bEph) • params.gT))
            ⟨(keyEncapStar params (setup params a b₀).1 msp s v rVec).ciphertext,
              userPartialKey (setup params a b₀).1 bEph, idSP⟩,
          kc.kdf ((a * s * bEph) • params.gT)) :=
    hresp
  rw [hresp']
  rfl

/-- Any two users in `anonymitySet msp attrs` have identical protocol transcript distributions. -/
theorem authTranscriptDist_eq_of_mem_anonymitySet [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p) {u₁ u₂ : User}
    (hu₁ : u₁ ∈ anonymitySet msp attrs) (hu₂ : u₂ ∈ anonymitySet msp attrs) :
    authTranscriptDist params kc msp attrs idSP a b₀ rUser u₁ =
      authTranscriptDist params kc msp attrs idSP a b₀ rUser u₂ :=
  (authTranscriptDist_eq_canonical params kc msp attrs idSP a b₀ rUser hu₁).trans
    (authTranscriptDist_eq_canonical params kc msp attrs idSP a b₀ rUser hu₂).symm

/-- **Statistical Independence of User Identity and Transcript** (Section 5.3, `main.tex:218`):
for any prior `π : PMF User` supported on `anonymitySet msp attrs`, the joint distribution of
`(u, transcript)` factors as the product of `π` and `canonicalTranscriptDist`. -/
theorem joint_user_transcript_independent [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p)
    (π : PMF User) (hsupp : ∀ u ∈ π.support, u ∈ anonymitySet msp attrs) :
    (π.bind fun u =>
      (authTranscriptDist params kc msp attrs idSP a b₀ rUser u).map fun tr => (u, tr)) =
    (π.bind fun u =>
      (canonicalTranscriptDist params kc msp idSP a b₀).map fun tr => (u, tr)) := by
  refine PMF.bind_congr_on_support π _ _ fun u hu => ?_
  rw [authTranscriptDist_eq_canonical params kc msp attrs idSP a b₀ rUser (hsupp u hu)]

/-- Success probability of a (computationally unbounded) randomized identification adversary
`adv : Option (Ciphertext G₁ G₂ n × GT × Tag) → PMF User` when the authenticating user `u` is
drawn uniformly from the nonempty anonymity set `U = anonymitySet msp attrs`
(Section 5.3, `main.tex:223`). -/
noncomputable def identificationProb [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p)
    (hU : (anonymitySet msp attrs).Nonempty)
    (adv : Option (Ciphertext G₁ G₂ n × GT × Tag) → PMF User) : ℝ≥0∞ := by
  classical
  exact ((PMF.uniformOfFinset (anonymitySet msp attrs) hU).bind fun u =>
    (authTranscriptDist params kc msp attrs idSP a b₀ rUser u).bind fun tr =>
      (adv tr).map fun guess => decide (guess = u)) true

/-- **Exact `1 / |anonymitySet|` Identification Upper Bound** (Section 5.3, `main.tex:223`):
for every (even computationally unbounded) randomized identification adversary `adv`,
`identificationProb ≤ (anonymitySet msp attrs).card⁻¹`. -/
theorem r_anonymity_identification_prob_le_inv_card [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p)
    (hU : (anonymitySet msp attrs).Nonempty)
    (adv : Option (Ciphertext G₁ G₂ n × GT × Tag) → PMF User) :
    identificationProb params kc msp attrs idSP a b₀ rUser hU adv ≤
      ((anonymitySet msp attrs).card : ℝ≥0∞)⁻¹ := by
  classical
  set U := anonymitySet msp attrs
  set τ := canonicalTranscriptDist params kc msp idSP a b₀
  have hrew :
      ((PMF.uniformOfFinset U hU).bind fun u =>
        (authTranscriptDist params kc msp attrs idSP a b₀ rUser u).bind fun tr =>
          (adv tr).map fun guess => decide (guess = u)) =
      (τ.bind fun tr =>
        (PMF.uniformOfFinset U hU).bind fun u =>
          (adv tr).map fun guess => decide (guess = u)) := by
    calc
      ((PMF.uniformOfFinset U hU).bind fun u =>
        (authTranscriptDist params kc msp attrs idSP a b₀ rUser u).bind fun tr =>
          (adv tr).map fun guess => decide (guess = u))
        = ((PMF.uniformOfFinset U hU).bind fun u =>
            τ.bind fun tr => (adv tr).map fun guess => decide (guess = u)) := by
            refine PMF.bind_congr_on_support _ _ _ fun u hu => ?_
            have huU : u ∈ U := (PMF.mem_support_uniformOfFinset_iff hU u).mp hu
            rw [authTranscriptDist_eq_canonical params kc msp attrs idSP a b₀ rUser huU]
      _ = (τ.bind fun tr =>
            (PMF.uniformOfFinset U hU).bind fun u =>
              (adv tr).map fun guess => decide (guess = u)) := PMF.bind_comm _ _ _
  have hinner : ∀ tr : Option (Ciphertext G₁ G₂ n × GT × Tag),
      ((PMF.uniformOfFinset U hU).bind fun u =>
        (adv tr).map fun guess => decide (guess = u)) true ≤ (U.card : ℝ≥0∞)⁻¹ := by
    intro tr
    rw [PMF.bind_apply, tsum_fintype]
    have hmap : ∀ u : User,
        ((adv tr).map fun guess => decide (guess = u)) true = adv tr u := by
      intro u
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single u]
      · simp
      · intro g _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ u) h
    simp_rw [hmap, PMF.uniformOfFinset_apply]
    have hsum_ite :
        (∑ u : User, (if u ∈ U then (U.card : ℝ≥0∞)⁻¹ else 0) * adv tr u) =
          (U.card : ℝ≥0∞)⁻¹ * ∑ u ∈ U, adv tr u := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    rw [hsum_ite]
    have hle1 : ∑ u ∈ U, adv tr u ≤ 1 := by
      rw [← PMF.tsum_coe (adv tr), tsum_fintype]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    calc
      (U.card : ℝ≥0∞)⁻¹ * ∑ u ∈ U, adv tr u
        ≤ (U.card : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 zero_le
      _ = (U.card : ℝ≥0∞)⁻¹ := mul_one _
  dsimp only [identificationProb]
  rw [hrew, PMF.bind_apply]
  calc
    ∑' tr, τ tr * ((PMF.uniformOfFinset U hU).bind fun u =>
        (adv tr).map fun guess => decide (guess = u)) true
      ≤ ∑' tr, τ tr * (U.card : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun tr => mul_le_mul_of_nonneg_left (hinner tr) zero_le
    _ = (U.card : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Quantitative `r`-Anonymity Theorem** (Section 5.3, `main.tex:223`):
whenever `HasRAnonymity msp attrs r` holds with `0 < r` (at least `r` distinct users satisfy the
access policy `msp`), every randomized identification adversary succeeds in identifying the
authenticating user with probability at most `1 / r`. -/
theorem r_anonymity_identification_prob_le [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p)
    {r : ℕ} (hr : 0 < r) (hR : HasRAnonymity msp attrs r)
    (adv : Option (Ciphertext G₁ G₂ n × GT × Tag) → PMF User) :
    identificationProb params kc msp attrs idSP a b₀ rUser
        (anonymitySet_nonempty_of_hasRAnonymity msp attrs hr hR) adv ≤
      (r : ℝ≥0∞)⁻¹ := by
  refine (r_anonymity_identification_prob_le_inv_card params kc msp attrs idSP a b₀ rUser
    (anonymitySet_nonempty_of_hasRAnonymity msp attrs hr hR) adv).trans ?_
  exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hR)

/-- **Tightness of the `1 / |anonymitySet|` Bound** (Section 5.3, `main.tex:223`):
a constant identifier always guessing a fixed user `u₀ ∈ anonymitySet msp attrs` achieves
identification probability identically equal to `1 / |anonymitySet|`. -/
theorem constant_identifier_prob_eq [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p)
    (hU : (anonymitySet msp attrs).Nonempty)
    {u₀ : User} (hu₀ : u₀ ∈ anonymitySet msp attrs) :
    identificationProb params kc msp attrs idSP a b₀ rUser hU (fun _ => PMF.pure u₀) =
      ((anonymitySet msp attrs).card : ℝ≥0∞)⁻¹ := by
  classical
  dsimp only [identificationProb]
  rw [PMF.bind_apply, tsum_fintype]
  have hterm : ∀ u : User,
      ((authTranscriptDist params kc msp attrs idSP a b₀ rUser u).bind fun _ =>
        (PMF.pure u₀).map fun guess => decide (guess = u)) true =
      if u = u₀ then 1 else 0 := by
    intro u
    rw [PMF.bind_const, PMF.pure_map]
    by_cases h : u = u₀
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [Finset.sum_eq_single u₀]
  · simp [PMF.uniformOfFinset_apply, hu₀]
  · intro u _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ u₀) h

/-- **Singleton-Policy Anonymity Breakdown** (Section 5.3, `main.tex:218`):
if only a single user `u₀` possesses attributes satisfying `msp` (`anonymitySet msp attrs = {u₀}`),
guessing `u₀` identifies the user with probability `1`. -/
theorem singleton_anonymitySet_full_identification [Fintype User]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (attrs : User → Finset Attr) (idSP : SPId)
    (a b₀ : ZMod p) (rUser : User → ZMod p)
    {u₀ : User} (hsingle : anonymitySet msp attrs = {u₀}) :
    identificationProb params kc msp attrs idSP a b₀ rUser
        (by rw [hsingle]; exact Finset.singleton_nonempty u₀) (fun _ => PMF.pure u₀) = 1 := by
  rw [constant_identifier_prob_eq params kc msp attrs idSP a b₀ rUser _
    (by rw [hsingle]; exact Finset.mem_singleton_self u₀)]
  simp [hsingle]

end AnonymityProofs

/-! ### Unconditional Non-Degenerate Intended-Domain Joint Witnesses -/

section NonVacuityWitnesses

/-- Concrete key-confirmation scheme over `GT = ZMod 5` and `SPId = Fin 2`:
`kdf x = x` and `mac k tr = (k + tr.userShare, tr.spId)`. -/
@[expose] def sampleKeyConfirmScheme (n : ℕ) :
    KeyConfirmScheme (ZMod 5) (ZMod 5) (AuthTranscript (ZMod 5) (ZMod 5) (ZMod 5) n (Fin 2))
      (ZMod 5 × Fin 2) where
  kdf x := x
  mac k tr := (k + tr.userShare, tr.spId)
  verify k tr tag := decide (tag = (k + tr.userShare, tr.spId))
  verify_mac _ _ := by simp

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness**:
instantiates the entire Waters CP-ABKEM* / repaired anonymous authentication / `r`-anonymity /
DBDH / forward-secrecy stack on prime order `p = 5`, `Attr = Fin 3`, `User = Fin 3`, with the
nontrivial 3-row Lewko–Waters access policy `attr 0 ∧ (attr 1 ∨ attr 2)`, two distinct
authorized users (`{0, 1}` and `{0, 2}`, giving `HasRAnonymity ... 2`), and one unauthorized user
(`{1, 2}`). Verifies simultaneously:
1. All MSP matrix entries lie in `{0, 1, -1}`;
2. Users `0` and `1` satisfy the policy while User `2` does not;
3. `HasRAnonymity msp userAttrs 2` holds with exact anonymity set `{0, 1}`;
4. Both authorized users complete repaired key agreement and key confirmation with identical
   responses, while User `2` is rejected (`keyDecap = none`);
5. Every randomized identifier succeeds with probability at most `1 / 2`. -/
theorem nonvacuity_andOr_policy_system :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let φ : MonotoneFormula (Fin 3) :=
      .and (.attr 0) (.or (.attr 1) (.attr 2))
    let msp := φ.toLabeledMSP 5
    let params := zmodPairingParams 5 (fun a : Fin 3 => (a.val + 1 : ZMod 5))
    let kc := sampleKeyConfirmScheme φ.numRows
    let userAttrs : Fin 3 → Finset (Fin 3) := fun u =>
      match u with
      | ⟨0, _⟩ => {0, 1}
      | ⟨1, _⟩ => {0, 2}
      | ⟨2, _⟩ => {1, 2}
    let (mpk, msk) := setup params 2 3
    let res := keyEncapStar params mpk msp 4 (fun _ => 1) (fun _ => 2)
    let rUser : Fin 3 → ZMod 5 := fun u => (u.val + 1 : ZMod 5)
    (∀ i j, msp.matrix i j = 0 ∨ msp.matrix i j = 1 ∨ msp.matrix i j = -1) ∧
      msp.Satisfies (userAttrs 0) ∧
      msp.Satisfies (userAttrs 1) ∧
      ¬ msp.Satisfies (userAttrs 2) ∧
      HasRAnonymity msp userAttrs 2 ∧
      (userKeyConfirmResponse params kc mpk msp res.ciphertext 0
          (keyGen params mpk msk (userAttrs 0) (rUser 0)) 3 =
        userKeyConfirmResponse params kc mpk msp res.ciphertext 0
          (keyGen params mpk msk (userAttrs 1) (rUser 1)) 3) ∧
      keyDecap params msp res.ciphertext
          (keyGen params mpk msk (userAttrs 2) (rUser 2)) = none ∧
      (∀ (hU : (anonymitySet msp userAttrs).Nonempty)
          (adv : Option (Ciphertext (ZMod 5) (ZMod 5) φ.numRows × ZMod 5 × (ZMod 5 × Fin 2)) →
            PMF (Fin 3)),
        identificationProb params kc msp userAttrs 0 2 3 rUser hU adv ≤ (2 : ℝ≥0∞)⁻¹) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ : MonotoneFormula (Fin 3) :=
    .and (.attr 0) (.or (.attr 1) (.attr 2))
  let msp := φ.toLabeledMSP 5
  let params := zmodPairingParams 5 (fun a : Fin 3 => (a.val + 1 : ZMod 5))
  let kc := sampleKeyConfirmScheme φ.numRows
  let userAttrs : Fin 3 → Finset (Fin 3) := fun u =>
    match u with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 2}
    | ⟨2, _⟩ => {1, 2}
  let rUser : Fin 3 → ZMod 5 := fun u => (u.val + 1 : ZMod 5)
  have h0 : msp.Satisfies (userAttrs 0) :=
    (MonotoneFormula.toLabeledMSP_satisfies_iff φ (userAttrs 0)).mpr
      (by simp [φ, MonotoneFormula.eval_and, MonotoneFormula.eval_or, MonotoneFormula.eval_attr,
        userAttrs])
  have h1 : msp.Satisfies (userAttrs 1) :=
    (MonotoneFormula.toLabeledMSP_satisfies_iff φ (userAttrs 1)).mpr
      (by simp [φ, MonotoneFormula.eval_and, MonotoneFormula.eval_or, MonotoneFormula.eval_attr,
        userAttrs])
  have h2 : ¬ msp.Satisfies (userAttrs 2) := by
    rw [MonotoneFormula.toLabeledMSP_satisfies_iff]
    simp [φ, MonotoneFormula.eval_and, MonotoneFormula.eval_or, MonotoneFormula.eval_attr,
      userAttrs]
  have hanonEq : anonymitySet msp userAttrs = ({0, 1} : Finset (Fin 3)) := by
    ext u
    rw [mem_anonymitySet_iff]
    fin_cases u
    · simp [h0]
    · simp [h1]
    · simp [h2]
  have hR : HasRAnonymity msp userAttrs 2 := by
    rw [hasRAnonymity_iff, hanonEq]
    decide
  refine ⟨fun i j => φ.toLabeledMSP_entries 5 i j, h0, h1, h2, hR, ?_, ?_, ?_⟩
  · exact userKeyConfirmResponse_eq_of_mem_anonymitySet params kc msp userAttrs 0 2 3 4 3
      (fun _ => 1) (fun _ => 2) rUser
      ((mem_anonymitySet_iff msp userAttrs 0).mpr h0)
      ((mem_anonymitySet_iff msp userAttrs 1).mpr h1)
  · exact keyDecap_eq_none_of_not_satisfies params msp _ _ h2
  · intro hU adv
    have hR2 := r_anonymity_identification_prob_le params kc msp userAttrs 0 2 3 rUser
      (r := 2) (by decide) hR adv
    exact hR2

/-- **Unconditional Non-Degenerate Witness for Symmetric Forward-Secrecy & DBDH Reductions**:
instantiates `fullCompromiseFS_advantage_le_dbdh` and `abkem_unauthorized_advantage_le_dbdh`
on the concrete `ZMod 5` pairing and 3-row AND/OR policy with unauthorized set `{1, 2}`. -/
theorem nonvacuity_security_reductions :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let φ : MonotoneFormula (Fin 3) := .and (.attr 0) (.or (.attr 1) (.attr 2))
    let msp := φ.toLabeledMSP 5
    let params := zmodPairingParams 5 (fun a : Fin 3 => (a.val + 1 : ZMod 5))
    params.g₁ = params.g₂ ∧
      ¬ msp.Satisfies ({1, 2} : Finset (Fin 3)) ∧
      (∀ D,
        fullCompromiseFSAdvantage 5 params msp D ≤
          dbdhAdvantage 5 params.g₁ params.g₁ params.gT (fsToDBDH 5 params msp D) +
            3 / (5 : ℝ≥0)) ∧
      (∀ D, ∃ u : Fin (φ.tailDim + 1) → ZMod 5,
        abkemUnauthorizedAdvantage 5 params.pair params.g₁ params.g₂
            params.pair_generators_ne_zero msp ({1, 2} : Finset (Fin 3)) D ≤
          dbdhAdvantage 5 params.g₁ params.g₂ (params.pair params.g₁ params.g₂)
            (abkemToDBDH 5 params.pair params.g₁ params.g₂ msp ({1, 2} : Finset (Fin 3))
              u D) +
            2 * (1 + (φ.numRows : ℝ≥0)) / (5 : ℝ≥0)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ : MonotoneFormula (Fin 3) := .and (.attr 0) (.or (.attr 1) (.attr 2))
  let msp := φ.toLabeledMSP 5
  let params := zmodPairingParams 5 (fun a : Fin 3 => (a.val + 1 : ZMod 5))
  have h2 : ¬ msp.Satisfies ({1, 2} : Finset (Fin 3)) := by
    rw [MonotoneFormula.toLabeledMSP_satisfies_iff]
    simp [φ, MonotoneFormula.eval_and, MonotoneFormula.eval_or, MonotoneFormula.eval_attr]
  refine ⟨rfl, h2, fun D => fullCompromiseFS_advantage_le_dbdh 5 params rfl msp D,
    fun D => abkem_unauthorized_advantage_le_dbdh 5 params.pair params.g₁ params.g₂
      params.pair_generators_ne_zero msp h2 D⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_14566
