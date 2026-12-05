module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Paul, Keshav Sinha, "Multiparty
   Authorization for Secure Data Storage in Cloud Environments using Improved Attribute-Based
   Encryption", arXiv:2512.23216, https://arxiv.org/abs/2512.23216. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import Papers.arxiv_2512_23216.Defs
public import Papers.arxiv_2512_23216.ParabolicShamir
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Storage Overhead and Information-Theoretic Security Analysis (Sections 4.3 & 4.4)

Formalization of Table 5 (Section 4.3) and Theorems 1, 2, and 3 (Section 4.4) of
`arXiv:2512.23216`, using `Cslib.Crypto.Protocols.SecretSharing.Scheme.PerfectlyPrivate` and
`CslibFrontier`'s `AccessScheme`, `PosteriorPrivate`, and `mutualInfo` APIs.

## Main results

* **Section 4.3 (Table 5 — Storage Overhead)**: `serverStorageDACMACS_eq_three_mul`,
  `serverStorage_lt_dacmacs`, `userStorage_lt_dacmacs`.
* **Section 4.4, Theorem 1 (Threshold Share Privacy)**:
  - Sharp privacy for `j < 3` shares: `theorem1_posterior_privacy`,
    `theorem1_equiv_zero_shares`, `theorem1_view_uniform`, `theorem1_mutualInfo_zero`.
  - Counterexample for unguarded `j ≥ 3` shares (`paper.md:511`):
    `theorem1_unguarded_counterexample`.
* **Section 4.4, Theorem 2 (Collusion Resistance)**:
  - Refutation of unbounded collusion resistance on the single-parabola scheme of Section 3.3
    (Algorithm 2, Table 1): `theorem2_single_parabola_collusion_attack`,
    `theorem2_table1_collusion_example` (three consumers `D₀, D₂, D₅` reconstruct `1234`
    without the Organization Server or Owner point).
  - Sharp `2`-collusion privacy on the single-parabola scheme:
    `theorem2_single_parabola_two_collusion_secure`.
  - Full unbounded collusion resistance on the per-consumer independent-parabola repair
    `multiUserAccessScheme`: `multiUserAccessScheme_authorized_reconstruct`,
    `theorem2_multiUser_collusion_resistance`.
* **Section 4.4, Theorem 3 (Compromised Owner Points & Two-Way ACL)**:
  - Single-parabola `3`-share compromise attack and `≤ 2`-share bound:
    `theorem3_single_parabola_compromise_attack`,
    `theorem3_single_parabola_bounded_compromise_secure`.
  - Full arbitrary owner-compromise (and consumer+server compromise) privacy on
    `multiUserAccessScheme`: `theorem3_multiUser_owner_compromise_resistance`,
    `theorem3_multiUser_receiver_and_server_compromise_resistance`.
  - Two-way ACL revocation guards: `twoWayACL_revoke_owner_denies`,
    `twoWayACL_revoke_orgServer_denies`.
* **Joint Non-Vacuity Witnesses**: `parabolic_security_nonvacuity_witness`,
  `multiUser_security_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2512_23216

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

/-! ### Section 4.3: Storage Overhead Comparison (Table 5) -/

/-- On the organization server, Yang's DAC-MACS storage overhead `(3 * K_c + 3) * |P_i|` is
exactly three times the proposed scheme's `(K_c + 1) * |P_i|` (Section 4.3, Table 5). -/
theorem serverStorageDACMACS_eq_three_mul (kC pSize : ℕ) :
    serverStorageDACMACS kC pSize = 3 * serverStorageProposed kC pSize := by
  rw [serverStorageDACMACS_eq, serverStorageProposed_eq]
  ring

/-- For any positive parameter size `|P_i| > 0`, the proposed scheme imposes strictly lower
organization-server storage overhead than Yang's DAC-MACS (Section 4.3, Table 5). -/
theorem serverStorage_lt_dacmacs (kC : ℕ) {pSize : ℕ} (hp : 0 < pSize) :
    serverStorageProposed kC pSize < serverStorageDACMACS kC pSize := by
  rw [serverStorageDACMACS_eq_three_mul, serverStorageProposed_eq]
  have hpos : 0 < (kC + 1) * pSize := Nat.mul_pos (Nat.succ_pos kC) hp
  omega

/-- On the user side, for `|P_i| > 0` and `m ≤ m_AA + 1` (in particular `m = m_AA`), the
proposed scheme's `(m + 1) * |P_i|` is strictly smaller than Yang's DAC-MACS `(m_AA + 3) * |P_i|`
(Section 4.3, Table 5). -/
theorem userStorage_lt_dacmacs {m mAA pSize : ℕ} (hp : 0 < pSize) (hm : m ≤ mAA + 1) :
    userStorageProposed m pSize < userStorageDACMACS mAA pSize := by
  rw [userStorageProposed_eq, userStorageDACMACS_eq]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hp

/-! ### Section 4.4: Helper Lemma Distinguishing Authorized Views -/

private theorem viewDist_ne_of_authorized {Secret Randomness Party Share : Type*}
    (scheme : Scheme Secret Randomness Party Share) {s : Finset Party}
    (hs : scheme.authorized s) {secret₀ secret₁ : Secret} (hne : secret₀ ≠ secret₁) :
    scheme.viewDist s secret₀ ≠ scheme.viewDist s secret₁ := by
  intro heq
  have hmap (m : Secret) :
      (scheme.viewDist s m).map (scheme.reconstruct s) = PMF.pure m := by
    change (scheme.gen.map (fun r => scheme.view s r m)).map (scheme.reconstruct s) = PMF.pure m
    rw [PMF.map_comp]
    have hconst :
        (scheme.reconstruct s ∘ fun r => scheme.view s r m) = Function.const Randomness m := by
      funext r
      exact scheme.reconstruct_view_eq_secret r m hs
    rw [hconst, PMF.map_const]
  have hpure : PMF.pure secret₀ = PMF.pure secret₁ := by
    rw [← hmap secret₀, ← hmap secret₁, heq]
  have h1 : (PMF.pure secret₀) secret₀ = (PMF.pure secret₁) secret₀ :=
    congrArg (fun μ => μ secret₀) hpure
  simp only [PMF.pure_apply, ↓reduceIte, hne] at h1
  exact one_ne_zero h1

/-! ### Section 4.4, Theorem 1: Threshold Share Privacy (`j < 3`) and Sharpness at `j ≥ 3` -/

/-- **Theorem 1 (Section 4.4, repaired with threshold guard `j < 3`)**: in the degree-2
parabolic Shamir scheme over `ZMod p`, if an attacker holds `s.card < 3` distinct shares
(i.e., `j ∈ {0, 1, 2}`), the posterior distribution on the secret key given the observed shares
equals the prior `secretDist`. -/
theorem theorem1_posterior_privacy {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    {s : Finset (Fin numUsers)} (hs : s.card < 3)
    (secretDist : PMF (ZMod p)) (v : s → ZMod p)
    (hv : v ∈ (secretDist.bind
      ((parabolicScheme (p := p) numUsers hmin hlt).viewDist s)).support) :
    (parabolicScheme (p := p) numUsers hmin hlt).posteriorSecretDist s secretDist v hv =
      secretDist := by
  have hunauth : ¬ (parabolicScheme (p := p) numUsers hmin hlt).authorized s := by
    rw [parabolicScheme_authorized_iff]
    omega
  exact (parabolicScheme (p := p) numUsers hmin hlt).perfectlyPrivate s hunauth secretDist v hv

/-- **Theorem 1 (Equivalence to Having Zero Shares, Section 4.4)**: possessing `j < 3` shares
gives the exact same posterior secret distribution as possessing `0` shares (`∅`). -/
theorem theorem1_equiv_zero_shares {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    {s : Finset (Fin numUsers)} (hs : s.card < 3)
    (secretDist : PMF (ZMod p)) (v : s → ZMod p)
    (hv : v ∈ (secretDist.bind
      ((parabolicScheme (p := p) numUsers hmin hlt).viewDist s)).support)
    (v₀ : (∅ : Finset (Fin numUsers)) → ZMod p)
    (hv₀ : v₀ ∈ (secretDist.bind
      ((parabolicScheme (p := p) numUsers hmin hlt).viewDist ∅)).support) :
    (parabolicScheme (p := p) numUsers hmin hlt).posteriorSecretDist s secretDist v hv =
      (parabolicScheme (p := p) numUsers hmin hlt).posteriorSecretDist ∅ secretDist v₀ hv₀ := by
  rw [theorem1_posterior_privacy numUsers hmin hlt hs secretDist v hv,
    theorem1_posterior_privacy numUsers hmin hlt (by simp : (∅ : Finset (Fin numUsers)).card < 3)
      secretDist v₀ hv₀]

/-- **Theorem 1 (Uniformity of Unauthorized Views)**: for any `s.card < 3` and any secret
`secret : ZMod p`, the view distribution of `s` is uniform on `s → ZMod p`. -/
theorem theorem1_view_uniform {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    {s : Finset (Fin numUsers)} (hs : s.card < 3) (secret : ZMod p) :
    (parabolicAccessScheme (p := p) numUsers hmin hlt).viewDist
        (uniformOfFintype (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt)))
        s secret =
      uniformOfFintype (s → ZMod p) := by
  have hunauth :
      ¬ (shamirUniformAccessScheme
          (parabolicShamirParams (p := p) numUsers hmin hlt)).access.authorized s := by
    rw [← parabolicAccessScheme_eq, parabolicAccessScheme_authorized_iff]
    omega
  rw [parabolicAccessScheme_eq]
  exact shamirUniform_viewDist_eq (parabolicShamirParams (p := p) numUsers hmin hlt) hunauth secret

/-- **Theorem 1 (Zero Mutual Information)**: for any `s.card < 3` and any secret prior
`secretDist : PMF (ZMod p)`, the mutual information between the secret and the attacker's `j`
shares is `0`. -/
theorem theorem1_mutualInfo_zero {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    {s : Finset (Fin numUsers)} (hs : s.card < 3) (secretDist : PMF (ZMod p)) :
    mutualInfo (jointSecretView
      (uniformOfFintype (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt)))
      (parabolicAccessScheme (p := p) numUsers hmin hlt).share s secretDist) = 0 := by
  have hunauth :
      ¬ (shamirUniformAccessScheme
          (parabolicShamirParams (p := p) numUsers hmin hlt)).access.authorized s := by
    rw [← parabolicAccessScheme_eq, parabolicAccessScheme_authorized_iff]
    omega
  rw [parabolicAccessScheme_eq]
  exact shamirUniform_mutualInfo_eq_zero
    (parabolicShamirParams (p := p) numUsers hmin hlt) hunauth secretDist

/-- **Counterexample to unguarded Theorem 1 (`paper.md:511`)**: without the threshold restriction
`j < 3`, any coalition `s` with `3 ≤ s.card` deterministically recovers the secret key and
induces distinct view distributions for distinct secrets `secret₀ ≠ secret₁` (unlike `0` shares). -/
theorem theorem1_unguarded_counterexample {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    {s : Finset (Fin numUsers)} (hs : 3 ≤ s.card)
    {secret₀ secret₁ : ZMod p} (hne : secret₀ ≠ secret₁) :
    (parabolicScheme (p := p) numUsers hmin hlt).viewDist s secret₀ ≠
      (parabolicScheme (p := p) numUsers hmin hlt).viewDist s secret₁ :=
  viewDist_ne_of_authorized (parabolicScheme (p := p) numUsers hmin hlt)
    ((parabolicScheme_authorized_iff numUsers hmin hlt s).mpr hs) hne

/-! ### Section 4.4, Theorem 2: Collusion Resistance (Attack, Bound, and Per-Consumer Repair) -/

/-- **Refutation of Unbounded Collusion Resistance on the Single-Parabola Scheme (Section 3.3,
Algorithm 2, Table 1, Theorem 2)**: in the paper's single-parabola construction with `numUsers ≥ 5`
and any designated Organization Server (`org`) and Owner (`owner`) points, there always exists a
coalition `s` of `3` colluding consumers disjoint from `{org, owner}` that deterministically
reconstructs every secret key `secret` and distinguishes every pair of distinct secrets
`secret₀ ≠ secret₁` without either the Organization Server point or the Owner point. -/
theorem theorem2_single_parabola_collusion_attack {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin5 : 5 ≤ numUsers) (hlt : numUsers < p) (org owner : Fin numUsers) :
    ∃ s : Finset (Fin numUsers),
      s.card = 3 ∧ org ∉ s ∧ owner ∉ s ∧
      (∀ (coeffs : Fin 2 → ZMod p) (secret : ZMod p),
        (parabolicScheme (p := p) numUsers (by omega) hlt).reconstruct s
          ((parabolicScheme (p := p) numUsers (by omega) hlt).view s coeffs secret) = secret) ∧
      (∀ {secret₀ secret₁ : ZMod p}, secret₀ ≠ secret₁ →
        (parabolicScheme (p := p) numUsers (by omega) hlt).viewDist s secret₀ ≠
          (parabolicScheme (p := p) numUsers (by omega) hlt).viewDist s secret₁) := by
  let avail : Finset (Fin numUsers) := Finset.univ \ ({org, owner} : Finset (Fin numUsers))
  have havail_card : 3 ≤ avail.card := by
    have hsub : ({org, owner} : Finset (Fin numUsers)) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : ({org, owner} : Finset (Fin numUsers)).card ≤ 2 := Finset.card_le_two
    have hcard : avail.card = numUsers - ({org, owner} : Finset (Fin numUsers)).card := by
      simp only [avail, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq havail_card
  have horg : org ∉ s := fun h => by
    have hm := hs_sub h
    simp only [avail, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, true_or,
      not_true_eq_false, and_false] at hm
  have howner : owner ∉ s := fun h => by
    have hm := hs_sub h
    simp only [avail, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, or_true,
      not_true_eq_false, and_false] at hm
  refine ⟨s, hs_card, horg, howner, ?_, ?_⟩
  · intro coeffs secret
    exact parabolicScheme_reconstruct_eq_secret numUsers (by omega) hlt coeffs secret (by omega)
  · intro secret₀ secret₁ hne
    exact theorem1_unguarded_counterexample numUsers (by omega) hlt (by omega) hne

/-- **Concrete Table 1 Collusion Attack (`paper.md:217-232, 312-332, 516-517`)**: on the paper's
own Table 1 parabola `F(X) = 94 X² + 166 X + 1234` (where Section 3.4.3 designates `D₁ = (2, 1942)`
as Organization Server and `D₃ = (4, 3402)` as Owner), the three remaining receivers
`D₀ = (1, 1494)`, `D₂ = (3, 2578)`, and `D₅ = (6, 5614)` collude to reconstruct `F(X)` and the
secret key `a₀ = 1234` without either `D₁` or `D₃`, both over `ℚ` and inside `parabolicScheme`
over `ZMod 6007`. -/
theorem theorem2_table1_collusion_example :
    have : Fact (Nat.Prime 6007) := ⟨prime_6007⟩
    let sch := parabolicScheme (p := 6007) 6 (by decide) (by decide)
    let coeffs : Fin 2 → ZMod 6007 := ![(166 : ZMod 6007), (94 : ZMod 6007)]
    let colluders : Finset (Fin 6) := {0, 2, 5}
    (1 : Fin 6) ∉ colluders ∧ (3 : Fin 6) ∉ colluders ∧
      lagrangeInterpolateThree (1 : ℚ) 3 6 1494 2578 5614 = table1Poly ∧
      (lagrangeInterpolateThree (1 : ℚ) 3 6 1494 2578 5614).eval 0 = 1234 ∧
      sch.reconstruct colluders (sch.view colluders coeffs 1234) = 1234 := by
  have : Fact (Nat.Prime 6007) := ⟨prime_6007⟩
  have h1494 : (table1Poly (F := ℚ)).eval 1 = 1494 := table1_values_rat.1
  have h2578 : (table1Poly (F := ℚ)).eval 3 = 2578 := table1_values_rat.2.2.1
  have h5614 : (table1Poly (F := ℚ)).eval 6 = 5614 := table1_values_rat.2.2.2.2.2
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [← h1494, ← h2578, ← h5614, table1Poly_eq]
    exact lagrangeInterpolateThree_parabolicPoly (by norm_num) (by norm_num) (by norm_num)
      1234 166 94
  · rw [← h1494, ← h2578, ← h5614, table1Poly_eq]
    exact lagrangeInterpolateThree_eval_zero (by norm_num) (by norm_num) (by norm_num)
      1234 166 94
  · exact parabolicScheme_reconstruct_eq_secret (p := 6007) 6 (by decide) (by decide)
      ![(166 : ZMod 6007), (94 : ZMod 6007)] 1234 (s := {0, 2, 5}) (by decide)

/-- **Sharp `2`-Collusion Privacy on the Single-Parabola Scheme (Theorem 2)**: if at most `2`
consumers collude on the single-parabola scheme (`s.card ≤ 2`), they gain zero information about
the secret key (uniform view and zero mutual information). -/
theorem theorem2_single_parabola_two_collusion_secure {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    {s : Finset (Fin numUsers)} (hs : s.card ≤ 2) (secret : ZMod p)
    (secretDist : PMF (ZMod p)) :
    (parabolicAccessScheme (p := p) numUsers hmin hlt).viewDist
        (uniformOfFintype (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt)))
        s secret = uniformOfFintype (s → ZMod p) ∧
      mutualInfo (jointSecretView
        (uniformOfFintype (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt)))
        (parabolicAccessScheme (p := p) numUsers hmin hlt).share s secretDist) = 0 :=
  ⟨theorem1_view_uniform numUsers hmin hlt (by omega) secret,
    theorem1_mutualInfo_zero numUsers hmin hlt (by omega) secretDist⟩

/-- **Authorized 3-Role Reconstruction in the Per-Consumer Independent-Parabola Scheme**: for
every consumer `u`, combining the three role shares `(u, .orgServer)`, `(u, .owner)`, and
`(u, .consumer)` deterministically reconstructs `secret`. -/
theorem multiUserAccessScheme_authorized_reconstruct {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {User : Type*} [Fintype User] [DecidableEq User]
    (coeffs : User → Shamir.Randomness (roleShamirParams (p := p) hp3))
    (secret : ZMod p) (u : User) :
    let triple : Finset (User × Role) := {(u, Role.orgServer), (u, Role.owner), (u, Role.consumer)}
    (multiUserAccessScheme (p := p) hp3 User).reconstruct triple
        ((multiUserAccessScheme (p := p) hp3 User).view triple coeffs secret) =
      secret := by
  intro triple
  refine (multiUserAccessScheme (p := p) hp3 User).reconstruct_view_eq_secret coeffs secret ?_
  rw [multiUserAccessScheme_access, multiUserAccessStructure_authorized_iff]
  exact ⟨u, by simp [triple], by simp [triple], by simp [triple]⟩

/-- **Theorem 2 (Repaired Full Unbounded Collusion Resistance via Per-Consumer Independent
Parabolas)**: when each consumer `u` receives shares from an independent degree-2 parabola
sharing `secret` across `{orgServer, owner, consumer}`, the coalition of **all** consumers
simultaneously (`allConsumers`, of arbitrary finite cardinality) is unauthorized, sees a uniform
secret-independent view distribution, leaves every secret prior unchanged (posterior privacy),
and has zero mutual information with the secret. -/
theorem theorem2_multiUser_collusion_resistance {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (User : Type*) [Fintype User] [DecidableEq User]
    (secret : ZMod p) (secretDist : PMF (ZMod p)) :
    let sch := multiUserAccessScheme (p := p) hp3 User
    let src := uniformOfFintype (User → Shamir.Randomness (roleShamirParams (p := p) hp3))
    let allConsumers : Finset (User × Role) := Finset.univ.image fun u : User => (u, Role.consumer)
    ¬ sch.access.authorized allConsumers ∧
      sch.viewDist src allConsumers secret = uniformOfFintype (allConsumers → ZMod p) ∧
      (∀ (v : allConsumers → ZMod p)
        (hv : v ∈ (secretDist.bind (sch.viewDist src allConsumers)).support),
          sch.posteriorSecretDist src allConsumers secretDist v hv = secretDist) ∧
      mutualInfo (jointSecretView src sch.share allConsumers secretDist) = 0 := by
  intro sch src allConsumers
  have hunauth : ¬ sch.access.authorized allConsumers := by
    rw [multiUserAccessScheme_access, multiUserAccessStructure_authorized_iff]
    rintro ⟨u, horg, _, _⟩
    simp only [allConsumers, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at horg
    obtain ⟨_, _, hrole⟩ := horg
    exact Role.noConfusion hrole
  refine ⟨hunauth, multiUserAccessScheme_viewDist_eq hp3 User hunauth secret, ?_, ?_⟩
  · intro v hv
    exact sch.perfectlyPrivate src (multiUserAccessScheme_sources_mem hp3 User) allConsumers
      hunauth secretDist v hv
  · exact sch.mutualInfo_view_eq_zero (multiUserAccessScheme_sources_mem hp3 User) hunauth
      secretDist

/-! ### Section 4.4, Theorem 3: Security Under Compromised Owner Points & Two-Way ACL -/

/-- **Single-Parabola 3-Share Compromise Attack (Theorem 3)**: on the single-parabola scheme
with `numUsers ≥ 4` and any distinct Organization Server (`org`) and Owner (`owner`) points,
there exists a 3-share compromised coalition `comp` containing `owner` and excluding `org`
(one Owner point plus two Receiver points) that deterministically recovers every secret and
distinguishes every pair of distinct secrets without the Organization Server point. -/
theorem theorem3_single_parabola_compromise_attack {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin4 : 4 ≤ numUsers) (hlt : numUsers < p)
    {org owner : Fin numUsers} (hne_oo : org ≠ owner) :
    ∃ comp : Finset (Fin numUsers),
      comp.card = 3 ∧ owner ∈ comp ∧ org ∉ comp ∧
      (∀ (coeffs : Fin 2 → ZMod p) (secret : ZMod p),
        (parabolicScheme (p := p) numUsers (by omega) hlt).reconstruct comp
          ((parabolicScheme (p := p) numUsers (by omega) hlt).view comp coeffs secret) = secret) ∧
      (∀ {secret₀ secret₁ : ZMod p}, secret₀ ≠ secret₁ →
        (parabolicScheme (p := p) numUsers (by omega) hlt).viewDist comp secret₀ ≠
          (parabolicScheme (p := p) numUsers (by omega) hlt).viewDist comp secret₁) := by
  let rest : Finset (Fin numUsers) := Finset.univ \ ({org, owner} : Finset (Fin numUsers))
  have hrest_card : 2 ≤ rest.card := by
    have hpair : ({org, owner} : Finset (Fin numUsers)).card ≤ 2 := Finset.card_le_two
    have hcard : rest.card = numUsers - ({org, owner} : Finset (Fin numUsers)).card := by
      simp only [rest, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨rset, hr_sub, hr_card⟩ := Finset.exists_subset_card_eq hrest_card
  have howner_not : owner ∉ rset := fun h => by
    have hm := hr_sub h
    simp only [rest, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, or_true,
      not_true_eq_false, and_false] at hm
  have horg_not : org ∉ rset := fun h => by
    have hm := hr_sub h
    simp only [rest, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, true_or,
      not_true_eq_false, and_false] at hm
  let comp : Finset (Fin numUsers) := insert owner rset
  have hcomp_card : comp.card = 3 := by
    rw [Finset.card_insert_of_notMem howner_not, hr_card]
  have horg_comp : org ∉ comp := by
    simp only [comp, Finset.mem_insert, not_or]
    exact ⟨hne_oo, horg_not⟩
  refine ⟨comp, hcomp_card, Finset.mem_insert_self owner rset, horg_comp, ?_, ?_⟩
  · intro coeffs secret
    exact parabolicScheme_reconstruct_eq_secret numUsers (by omega) hlt coeffs secret (by omega)
  · intro secret₀ secret₁ hne
    exact theorem1_unguarded_counterexample numUsers (by omega) hlt (by omega) hne

/-- **Single-Parabola Bounded Compromise Privacy (Theorem 3)**: if at most one Owner point and
at most one Receiver point are compromised (`s.card ≤ 2`), the single-parabola scheme maintains
perfect privacy (uniform view and zero mutual information). -/
theorem theorem3_single_parabola_bounded_compromise_secure {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    (owner recv : Fin numUsers) (secret : ZMod p) (secretDist : PMF (ZMod p)) :
    let comp : Finset (Fin numUsers) := {owner, recv}
    (parabolicAccessScheme (p := p) numUsers hmin hlt).viewDist
        (uniformOfFintype (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt)))
        comp secret = uniformOfFintype (comp → ZMod p) ∧
      mutualInfo (jointSecretView
        (uniformOfFintype (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt)))
        (parabolicAccessScheme (p := p) numUsers hmin hlt).share comp secretDist) = 0 := by
  intro comp
  have hcard : comp.card ≤ 2 := Finset.card_le_two
  exact theorem2_single_parabola_two_collusion_secure numUsers hmin hlt hcard secret secretDist

/-- **Theorem 3 (Repaired Arbitrary Owner-Point Compromise Resistance)**: in the per-consumer
independent-parabola scheme `multiUserAccessScheme`, even if **every** Data Owner point AND
**every** Consumer point across all users are simultaneously compromised (while the Organization
Server withholds its shares), the adversary coalition remains unauthorized, observes a uniform
secret-independent view, leaves every secret prior unchanged, and has zero mutual information. -/
theorem theorem3_multiUser_owner_compromise_resistance {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (User : Type*) [Fintype User] [DecidableEq User]
    (secret : ZMod p) (secretDist : PMF (ZMod p)) :
    let sch := multiUserAccessScheme (p := p) hp3 User
    let src := uniformOfFintype (User → Shamir.Randomness (roleShamirParams (p := p) hp3))
    let compromised : Finset (User × Role) :=
      Finset.univ.filter fun party : User × Role => party.2 ≠ Role.orgServer
    ¬ sch.access.authorized compromised ∧
      sch.viewDist src compromised secret = uniformOfFintype (compromised → ZMod p) ∧
      (∀ (v : compromised → ZMod p)
        (hv : v ∈ (secretDist.bind (sch.viewDist src compromised)).support),
          sch.posteriorSecretDist src compromised secretDist v hv = secretDist) ∧
      mutualInfo (jointSecretView src sch.share compromised secretDist) = 0 := by
  intro sch src compromised
  have hunauth : ¬ sch.access.authorized compromised := by
    rw [multiUserAccessScheme_access, multiUserAccessStructure_authorized_iff]
    rintro ⟨u, horg, _, _⟩
    simp only [compromised, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      not_true_eq_false] at horg
  refine ⟨hunauth, multiUserAccessScheme_viewDist_eq hp3 User hunauth secret, ?_, ?_⟩
  · intro v hv
    exact sch.perfectlyPrivate src (multiUserAccessScheme_sources_mem hp3 User) compromised
      hunauth secretDist v hv
  · exact sch.mutualInfo_view_eq_zero (multiUserAccessScheme_sources_mem hp3 User) hunauth
      secretDist

/-- **Theorem 3 (Symmetric Receiver-and-Server Compromise Resistance)**: symmetrically, even if
all Receiver points and all Organization Server points are compromised while the Data Owner
withholds Owner points, the adversary still obtains zero information (`mutualInfo = 0` and
unchanged posterior). -/
theorem theorem3_multiUser_receiver_and_server_compromise_resistance {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (User : Type*) [Fintype User] [DecidableEq User]
    (secret : ZMod p) (secretDist : PMF (ZMod p)) :
    let sch := multiUserAccessScheme (p := p) hp3 User
    let src := uniformOfFintype (User → Shamir.Randomness (roleShamirParams (p := p) hp3))
    let compromised : Finset (User × Role) :=
      Finset.univ.filter fun party : User × Role => party.2 ≠ Role.owner
    ¬ sch.access.authorized compromised ∧
      sch.viewDist src compromised secret = uniformOfFintype (compromised → ZMod p) ∧
      (∀ (v : compromised → ZMod p)
        (hv : v ∈ (secretDist.bind (sch.viewDist src compromised)).support),
          sch.posteriorSecretDist src compromised secretDist v hv = secretDist) ∧
      mutualInfo (jointSecretView src sch.share compromised secretDist) = 0 := by
  intro sch src compromised
  have hunauth : ¬ sch.access.authorized compromised := by
    rw [multiUserAccessScheme_access, multiUserAccessStructure_authorized_iff]
    rintro ⟨u, _, hown, _⟩
    simp only [compromised, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      not_true_eq_false] at hown
  refine ⟨hunauth, multiUserAccessScheme_viewDist_eq hp3 User hunauth secret, ?_, ?_⟩
  · intro v hv
    exact sch.perfectlyPrivate src (multiUserAccessScheme_sources_mem hp3 User) compromised
      hunauth secretDist v hv
  · exact sch.mutualInfo_view_eq_zero (multiUserAccessScheme_sources_mem hp3 User) hunauth
      secretDist

/-- In the two-way ACL authentication layer (Section 4.4, Theorem 3 proof), removing a user from
the Data Owner ACL denies authentication even if the Organization Server ACL still lists them. -/
theorem twoWayACL_revoke_owner_denies {User : Type*} [DecidableEq User]
    (policy : TwoWayACLPolicy User) (u : User) :
    ¬ ({ policy with ownerACL := policy.ownerACL.erase u } : TwoWayACLPolicy User).canAuthenticate
        u := by
  rw [TwoWayACLPolicy.canAuthenticate_iff]
  simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true]

/-- In the two-way ACL authentication layer (Section 4.4, Theorem 3 proof), removing a user from
the Organization Server ACL denies authentication even if the Data Owner ACL still lists them. -/
theorem twoWayACL_revoke_orgServer_denies {User : Type*} [DecidableEq User]
    (policy : TwoWayACLPolicy User) (u : User) :
    ¬ ({ policy with orgServerACL := policy.orgServerACL.erase u } :
        TwoWayACLPolicy User).canAuthenticate u := by
  rw [TwoWayACLPolicy.canAuthenticate_iff]
  simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true]

/-- Unconditional non-degenerate witness for `TwoWayACLPolicy`: user `0` is authorized by both
ACLs (`canAuthenticate`), user `1` is denied for lacking Owner approval, and revoking user `0`
from either ACL denies access. -/
theorem twoWayACL_nonvacuity_witness :
    let policy : TwoWayACLPolicy (Fin 4) := { orgServerACL := {0, 1}, ownerACL := {0, 2} }
    policy.canAuthenticate 0 ∧ ¬ policy.canAuthenticate 1 ∧
      ¬ ({ policy with ownerACL := policy.ownerACL.erase 0 } :
          TwoWayACLPolicy (Fin 4)).canAuthenticate 0 ∧
      ¬ ({ policy with orgServerACL := policy.orgServerACL.erase 0 } :
          TwoWayACLPolicy (Fin 4)).canAuthenticate 0 := by
  intro policy
  refine ⟨?_, ?_, twoWayACL_revoke_owner_denies policy 0,
    twoWayACL_revoke_orgServer_denies policy 0⟩
  · rw [TwoWayACLPolicy.canAuthenticate_iff]
    exact ⟨by decide, by decide⟩
  · rw [TwoWayACLPolicy.canAuthenticate_iff]
    intro h
    exact absurd h.2 (by decide)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness for the single-parabola scheme (`p = 6007`, `numUsers = 6`,
secret `1234`, Table 1 parabola): simultaneously verifies authorized 3-party reconstruction,
2-share zero mutual information, and 3-consumer collusion recovery without Org/Owner. -/
theorem parabolic_security_nonvacuity_witness :
    have : Fact (Nat.Prime 6007) := ⟨prime_6007⟩
    let sch := parabolicScheme (p := 6007) 6 (by decide) (by decide)
    let acc := parabolicAccessScheme (p := 6007) 6 (by decide) (by decide)
    let src := uniformOfFintype
      (Shamir.Randomness (parabolicShamirParams (p := 6007) 6 (by decide) (by decide)))
    let coeffs : Fin 2 → ZMod 6007 := ![(166 : ZMod 6007), (94 : ZMod 6007)]
    sch.reconstruct {1, 3, 4} (sch.view {1, 3, 4} coeffs 1234) = 1234 ∧
      mutualInfo (jointSecretView src acc.share ({0, 2} : Finset (Fin 6))
        (uniformOfFintype (ZMod 6007))) = 0 ∧
      sch.reconstruct {0, 2, 5} (sch.view {0, 2, 5} coeffs 1234) = 1234 := by
  have : Fact (Nat.Prime 6007) := ⟨prime_6007⟩
  exact ⟨parabolicScheme_reconstruct_eq_secret (p := 6007) 6 (by decide) (by decide)
      ![(166 : ZMod 6007), (94 : ZMod 6007)] 1234 (s := {1, 3, 4}) (by decide),
    theorem1_mutualInfo_zero (p := 6007) 6 (by decide) (by decide)
      (s := {0, 2}) (by decide) (uniformOfFintype (ZMod 6007)),
    parabolicScheme_reconstruct_eq_secret (p := 6007) 6 (by decide) (by decide)
      ![(166 : ZMod 6007), (94 : ZMod 6007)] 1234 (s := {0, 2, 5}) (by decide)⟩

/-- Unconditional non-degenerate witness for the per-consumer independent-parabola scheme
(`p = 7`, `User = Fin 4`, secret `5 : ZMod 7`): simultaneously verifies authorized 3-role
reconstruction for user `0`, full 4-consumer collusion privacy (`mutualInfo = 0`), and full
8-share owner+consumer compromise privacy (`mutualInfo = 0`). -/
theorem multiUser_security_nonvacuity_witness :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let sch := multiUserAccessScheme (p := 7) (by decide) (Fin 4)
    let src := uniformOfFintype (Fin 4 → Shamir.Randomness (roleShamirParams (p := 7) (by decide)))
    let coeffs : Fin 4 → Shamir.Randomness (roleShamirParams (p := 7) (by decide)) :=
      fun u => ![((u.val + 1 : ℕ) : ZMod 7), ((u.val + 2 : ℕ) : ZMod 7)]
    let triple : Finset (Fin 4 × Role) :=
      {((0 : Fin 4), Role.orgServer), ((0 : Fin 4), Role.owner), ((0 : Fin 4), Role.consumer)}
    let allConsumers : Finset (Fin 4 × Role) :=
      Finset.univ.image fun u : Fin 4 => (u, Role.consumer)
    let compOwnerCons : Finset (Fin 4 × Role) :=
      Finset.univ.filter fun party : Fin 4 × Role => party.2 ≠ Role.orgServer
    sch.reconstruct triple (sch.view triple coeffs 5) = 5 ∧
      mutualInfo (jointSecretView src sch.share allConsumers (uniformOfFintype (ZMod 7))) = 0 ∧
      mutualInfo (jointSecretView src sch.share compOwnerCons (uniformOfFintype (ZMod 7))) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨multiUserAccessScheme_authorized_reconstruct (p := 7) (by decide)
      (fun u : Fin 4 => ![((u.val + 1 : ℕ) : ZMod 7), ((u.val + 2 : ℕ) : ZMod 7)]) 5 0,
    (theorem2_multiUser_collusion_resistance (p := 7) (by decide) (Fin 4) 5
      (uniformOfFintype (ZMod 7))).2.2.2,
    (theorem3_multiUser_owner_compromise_resistance (p := 7) (by decide) (Fin 4) 5
      (uniformOfFintype (ZMod 7))).2.2.2⟩

end Papers.arxiv_2512_23216
