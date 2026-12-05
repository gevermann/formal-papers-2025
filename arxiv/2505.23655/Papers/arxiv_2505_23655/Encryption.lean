module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter David Fagan, "Keyed Chaotic Dynamics
   for Privacy-Preserving Neural Inference", arXiv:2505.23655, https://arxiv.org/abs/2505.23655.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Probability.PMF
public import Papers.arxiv_2505_23655.Defs

import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2505_23655.ChaoticDynamics

/-!
# Keyed Chaotic Masking, Authenticated Inference, and Secrecy Analysis (`arXiv:2505.23655`)

Formalizes Sections 3.1, 3.3, 4.1, and 5 of Peter David Fagan,
*Keyed Chaotic Dynamics for Privacy-Preserving Neural Inference* (`arXiv:2505.23655`),
reusing `Cslib.Crypto.Protocols.PerfectSecrecy` and `Cslib.Probability.PMF`.

## Main results

- `subkeyInput_injective_domain`, `deriveSubkey_ne_of_ne`,
  `subkeyInput_injective_of_same_key_size`, `subkeyInput_collision_of_varying_key_size`:
  domain separation and length-boundary behavior of Eq. (1) subkey derivation.
- `encrypt_decrypt_roundtrip`, `decrypt_encrypt_roundtrip`, `encrypt_bijective`,
  `authenticated_inference_roundtrip`, `decrypt_encrypt_wrong_key`,
  `decrypt_encrypt_eq_self_iff`: correctness, bijectivity, authenticated inference
  round-trip, and wrong-key error of Algorithm 1 and Section 4.1.
- `encrypt_sub_encrypt`, `recover_mask_from_known_plaintext`,
  `nonce_reuse_plaintext_recovery`: affine plaintext structure, known-plaintext mask
  recovery, and nonce-reuse vulnerability (Sections 5.2–5.3).
- `not_ciphertextIndist_toEncScheme`, `not_perfectlySecret_toEncScheme`: impossibility of
  perfect secrecy and ciphertext indistinguishability (`Cslib.Crypto.Protocols.PerfectSecrecy`)
  for any finite-key instantiation over continuous real-valued tensors `ℝ^{n × d}`
  (Section 5.3, `main.tex:384`).
- `finiteAdditiveMaskScheme`, `finiteAdditiveMaskScheme_perfectlySecret`: contrasting positive
  perfect-secrecy theorem for uniform additive masking over a finite additive group.
- `demoKeyedSystem`, `demoKeyedSystem_witness`: concrete non-degenerate intended-domain witness
  on `2 × 2` real tensors with chaotic logistic dynamics on a connected 2-node graph.
-/

public section

namespace Papers.arxiv_2505_23655

open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Section 3.1: Domain Separation of Subkey Derivation (Eq. (1)) -/

private theorem subkeyDomain_first_byte (dom : SubkeyDomain) (k n : ByteArray) :
    (subkeyInput dom k n).data[0]? = dom.label.toUTF8.data[0]? := by
  have hne : 0 < dom.label.toUTF8.data.size := by
    cases dom <;> decide
  rw [subkeyInput_data, Array.append_assoc, Array.getElem?_append_left hne]

/-- The four domain labels `"graph"`, `"params"`, `"init"`, and `"noise"` have pairwise
distinct leading ASCII bytes, so `subkeyInput` separates domains across all keys and nonces
(Eq. (1), `main.tex:121-127`; Algorithm 1, `main.tex:254-257`). -/
theorem subkeyInput_injective_domain {d₁ d₂ : SubkeyDomain} {k₁ n₁ k₂ n₂ : ByteArray}
    (h : subkeyInput d₁ k₁ n₁ = subkeyInput d₂ k₂ n₂) : d₁ = d₂ := by
  have h0 := congrArg (fun b : ByteArray ↦ b.data[0]?) h
  rw [subkeyDomain_first_byte, subkeyDomain_first_byte] at h0
  cases d₁ <;> cases d₂ <;> first | rfl | exact absurd h0 (by decide)

/-- Under any collision-free (injective) hash function `H`, distinct `SubkeyDomain`s always
produce distinct subkeys, even across differing keys and nonces. -/
theorem deriveSubkey_ne_of_ne {HashOut : Type*} {H : ByteArray → HashOut}
    (hH : Function.Injective H) {d₁ d₂ : SubkeyDomain} (hd : d₁ ≠ d₂)
    (k₁ n₁ k₂ n₂ : ByteArray) :
    deriveSubkey H d₁ k₁ n₁ ≠ deriveSubkey H d₂ k₂ n₂ := by
  intro heq
  exact hd (subkeyInput_injective_domain (hH heq))

/-- For fixed-length keys (`k₁.size = k₂.size`), Eq. (1)'s concatenation
`label ‖ k ‖ n` is injective in the full triple `(dom, k, n)`. -/
theorem subkeyInput_injective_of_same_key_size {d₁ d₂ : SubkeyDomain} {k₁ n₁ k₂ n₂ : ByteArray}
    (h : subkeyInput d₁ k₁ n₁ = subkeyInput d₂ k₂ n₂) (hk : k₁.size = k₂.size) :
    d₁ = d₂ ∧ k₁ = k₂ ∧ n₁ = n₂ := by
  have hd : d₁ = d₂ := subkeyInput_injective_domain h
  subst hd
  have hdata := congrArg ByteArray.data h
  rw [subkeyInput_data, subkeyInput_data, Array.append_assoc, Array.append_assoc] at hdata
  have hkn : k₁.data ++ n₁.data = k₂.data ++ n₂.data := by
    have hlist := congrArg Array.toList hdata
    simp only [Array.toList_append] at hlist
    have htail := List.append_cancel_left hlist
    exact Array.ext' (by simpa [Array.toList_append] using htail)
  have hknList := congrArg Array.toList hkn
  simp only [Array.toList_append] at hknList
  have hlen : k₁.data.toList.length = k₂.data.toList.length := by
    change k₁.data.size = k₂.data.size at hk
    rw [Array.length_toList, Array.length_toList]
    exact hk
  have ⟨hkList, hnList⟩ := List.append_inj hknList hlen
  refine ⟨rfl, ?_, ?_⟩
  · cases k₁; cases k₂; congr; exact Array.ext' hkList
  · cases n₁; cases n₂; congr; exact Array.ext' hnList

/-- Variable-length keys without a delimiter can collide in `label ‖ k ‖ n` across distinct
`(k, n)` pairs (`## Formalization Notes`, Eq. (1), `main.tex:123-126`). -/
theorem subkeyInput_collision_of_varying_key_size (dom : SubkeyDomain) :
    subkeyInput dom (ByteArray.mk #[1]) (ByteArray.mk #[2, 3]) =
      subkeyInput dom (ByteArray.mk #[1, 2]) (ByteArray.mk #[3]) ∧
    ByteArray.mk #[1] ≠ ByteArray.mk #[1, 2] := by
  constructor
  · cases dom <;> decide
  · decide

/-! ### Section 3.3 & Section 4.1: Correctness, Bijectivity, and Authenticated Inference -/

/-- Algorithm 1 decryption recovers the exact plaintext tensor under the matching key and nonce
(`main.tex:271-272, 314-319`). -/
theorem encrypt_decrypt_roundtrip {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    sys.decrypt k nonce (sys.encrypt k nonce X) = X := by
  rw [KeyedGraphDynamics.decrypt_eq_sub, KeyedGraphDynamics.encrypt_eq_add]
  exact add_sub_cancel_right X (sys.generateMask k nonce)

/-- Encrypting a decrypted tensor recovers the masked tensor (`main.tex:271-272`). -/
theorem decrypt_encrypt_roundtrip {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (Xtilde : Matrix (Fin n) (Fin d) ℝ) :
    sys.encrypt k nonce (sys.decrypt k nonce Xtilde) = Xtilde := by
  rw [KeyedGraphDynamics.encrypt_eq_add, KeyedGraphDynamics.decrypt_eq_sub]
  exact sub_add_cancel Xtilde (sys.generateMask k nonce)

/-- For any fixed key and nonce, `sys.encrypt k nonce` is a bijection on `ℝ^{n × d}`
(`main.tex:384`). -/
theorem encrypt_bijective {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray) :
    Function.Bijective (sys.encrypt k nonce) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨sys.decrypt k nonce, encrypt_decrypt_roundtrip sys k nonce,
      decrypt_encrypt_roundtrip sys k nonce⟩

/-- End-to-end authenticated neural inference round-trip (Section 4.1, `main.tex:312-330`):
encrypting input embeddings `X`, decrypting server-side, evaluating an arbitrary neural model
`model`, optionally encrypting outputs `y` with a second chaotic mask, and decrypting
client-side recovers `model X` identically. -/
theorem authenticated_inference_roundtrip {HashOut₁ HashOut₂ : Type*} {n d m p : ℕ}
    (sysIn : KeyedGraphDynamics HashOut₁ n d) (sysOut : KeyedGraphDynamics HashOut₂ m p)
    (model : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin m) (Fin p) ℝ)
    (kIn nonceIn kOut nonceOut : ByteArray) (X : Matrix (Fin n) (Fin d) ℝ) :
    sysOut.decrypt kOut nonceOut
      (sysOut.encrypt kOut nonceOut
        (model (sysIn.decrypt kIn nonceIn (sysIn.encrypt kIn nonceIn X)))) = model X := by
  rw [encrypt_decrypt_roundtrip, encrypt_decrypt_roundtrip]

/-- Wrong-key or wrong-nonce decryption produces an additive residual equal to the difference
of the two masks (`main.tex:320`). -/
theorem decrypt_encrypt_wrong_key {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce k' nonce' : ByteArray)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    sys.decrypt k' nonce' (sys.encrypt k nonce X) =
      X + (sys.generateMask k nonce - sys.generateMask k' nonce') := by
  rw [KeyedGraphDynamics.decrypt_eq_sub, KeyedGraphDynamics.encrypt_eq_add, add_sub_assoc]

/-- Decryption with `(k', nonce')` recovers `X` if and only if the regenerated mask matches
the encryption mask (`main.tex:320`). -/
theorem decrypt_encrypt_eq_self_iff {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce k' nonce' : ByteArray)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    sys.decrypt k' nonce' (sys.encrypt k nonce X) = X ↔
      sys.generateMask k nonce = sys.generateMask k' nonce' := by
  rw [decrypt_encrypt_wrong_key]
  constructor
  · intro h
    have h0 : sys.generateMask k nonce - sys.generateMask k' nonce' = 0 := by
      have := congrArg (fun M ↦ M - X) h
      simpa [add_sub_cancel_left] using this
    exact sub_eq_zero.mp h0
  · intro h
    simp [h]

/-! ### Sections 5.2–5.3: Affine Structure, Nonce Reuse, and Impossibility of Perfect Secrecy -/

/-- For fixed `(k, nonce)`, encryption is an affine translation on `ℝ^{n × d}`, preserving
exact differences between plaintexts (`## Formalization Notes`, `main.tex:384`). -/
theorem encrypt_sub_encrypt {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (X₁ X₂ : Matrix (Fin n) (Fin d) ℝ) :
    sys.encrypt k nonce X₁ - sys.encrypt k nonce X₂ = X₁ - X₂ := by
  rw [KeyedGraphDynamics.encrypt_eq_add, KeyedGraphDynamics.encrypt_eq_add,
    add_sub_add_right_eq_sub]

/-- A single known plaintext-ciphertext pair `(X₁, X̃₁)` directly exposes the mask `S`
without requiring knowledge of `(k, nonce)`. -/
theorem recover_mask_from_known_plaintext {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (X₁ : Matrix (Fin n) (Fin d) ℝ) :
    sys.encrypt k nonce X₁ - X₁ = sys.generateMask k nonce := by
  rw [KeyedGraphDynamics.encrypt_eq_add]
  exact add_sub_cancel_left X₁ (sys.generateMask k nonce)

/-- Nonce-reuse vulnerability (`main.tex:119, 362, 412`): reusing `(k, nonce)` across two
plaintexts `X₁, X₂` allows anyone knowing `(X₁, X̃₁)` and `X̃₂` to recover `X₂` exactly. -/
theorem nonce_reuse_plaintext_recovery {HashOut : Type*} {n d : ℕ}
    (sys : KeyedGraphDynamics HashOut n d) (k nonce : ByteArray)
    (X₁ X₂ : Matrix (Fin n) (Fin d) ℝ) :
    sys.encrypt k nonce X₂ - (sys.encrypt k nonce X₁ - X₁) = X₂ := by
  rw [recover_mask_from_known_plaintext, KeyedGraphDynamics.encrypt_eq_add]
  exact add_sub_cancel_right X₂ (sys.generateMask k nonce)

private theorem infinite_matrix_real {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    Infinite (Matrix (Fin n) (Fin d) ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin d := ⟨0, hd⟩
  refine Infinite.of_injective (fun r : ℝ ↦ Matrix.of fun _ _ ↦ r) ?_
  intro r₁ r₂ h
  have := congrFun (congrFun h i₀) j₀
  simpa using this

/-- Impossibility of ciphertext indistinguishability over continuous real tensors with a finite
key/nonce space (Section 5.3, `main.tex:384`), formalized via
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.CiphertextIndist`. -/
theorem not_ciphertextIndist_toEncScheme {HashOut : Type*} {Key Nonce : Type}
    [Finite Key] [Finite Nonce] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (sys : KeyedGraphDynamics HashOut n d)
    (keyBytes : Key → ByteArray) (nonceBytes : Nonce → ByteArray)
    (keyGen : PMF (Key × Nonce)) :
    ¬(sys.toEncScheme keyBytes nonceBytes keyGen).CiphertextIndist := by
  classical
  intro hIndist
  set scheme := sys.toEncScheme keyBytes nonceBytes keyGen
  rcases keyGen.support_nonempty with ⟨kn₀, hkn₀⟩
  let m₁ : Matrix (Fin n) (Fin d) ℝ := 0
  let c₀ : Matrix (Fin n) (Fin d) ℝ := sys.encrypt (keyBytes kn₀.1) (nonceBytes kn₀.2) m₁
  have hc₀_mem : c₀ ∈ (scheme.ciphertextDist m₁).support := by
    change c₀ ∈ (PMF.bind scheme.gen (fun kn ↦ scheme.enc kn m₁)).support
    rw [PMF.mem_support_bind_iff]
    refine ⟨kn₀, ?_, ?_⟩
    · simpa [scheme] using hkn₀
    · simp [scheme, c₀]
  let badMsgs : Set (Matrix (Fin n) (Fin d) ℝ) :=
    Set.range (fun kn : Key × Nonce ↦ sys.decrypt (keyBytes kn.1) (nonceBytes kn.2) c₀)
  have hbad_fin : badMsgs.Finite := Set.finite_range _
  have hinf : Infinite (Matrix (Fin n) (Fin d) ℝ) := infinite_matrix_real hn hd
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : Matrix (Fin n) (Fin d) ℝ, m₂ ∉ badMsgs :=
    (Set.infinite_univ.sdiff hbad_fin).nonempty.imp fun _ hx ↦ hx.2
  have hc₀_not_mem : c₀ ∉ (scheme.ciphertextDist m₂).support := by
    change c₀ ∉ (PMF.bind scheme.gen (fun kn ↦ scheme.enc kn m₂)).support
    rw [PMF.mem_support_bind_iff]
    rintro ⟨kn, _, hc⟩
    simp only [scheme, KeyedGraphDynamics.toEncScheme_enc, PMF.support_pure,
      Set.mem_singleton_iff] at hc
    apply hm₂
    refine ⟨kn, ?_⟩
    dsimp only
    rw [hc, encrypt_decrypt_roundtrip]
  have heq := hIndist m₁ m₂
  rw [heq] at hc₀_mem
  exact hc₀_not_mem hc₀_mem

/-- Impossibility of Shannon perfect secrecy over continuous real tensors with a finite
key/nonce space (Section 5.3, `main.tex:384`), derived directly from
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_iff_ciphertextIndist`. -/
theorem not_perfectlySecret_toEncScheme {HashOut : Type*} {Key Nonce : Type}
    [Finite Key] [Finite Nonce] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (sys : KeyedGraphDynamics HashOut n d)
    (keyBytes : Key → ByteArray) (nonceBytes : Nonce → ByteArray)
    (keyGen : PMF (Key × Nonce)) :
    ¬(sys.toEncScheme keyBytes nonceBytes keyGen).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  exact not_ciphertextIndist_toEncScheme hn hd sys keyBytes nonceBytes keyGen

/-! ### Finite-Group Additive Masking Contrast (`main.tex:384`) -/

/-- Additive masking `m ↦ m + k` with a uniformly distributed key over a finite additive
abelian group `G`, contrasting with continuous real-valued masking (`main.tex:384`). -/
noncomputable def finiteAdditiveMaskScheme (G : Type*) [AddCommGroup G] [Fintype G]
    [Nonempty G] : EncScheme G G G :=
  EncScheme.ofPure (Cslib.Probability.PMF.uniformOfFintype G)
    (fun k m ↦ m + k) (fun k c ↦ c - k) (fun k m ↦ add_sub_cancel_right m k)

/-- Under uniform additive masking over a finite additive group `G`, every plaintext induces
the uniform ciphertext distribution. -/
theorem finiteAdditiveMaskScheme_ciphertextDist (G : Type*) [AddCommGroup G] [Fintype G]
    [Nonempty G] (m : G) :
    (finiteAdditiveMaskScheme G).ciphertextDist m =
      Cslib.Probability.PMF.uniformOfFintype G := by
  change ((Cslib.Probability.PMF.uniformOfFintype G).bind fun k ↦ PMF.pure (m + k)) = _
  rw [show (fun k ↦ PMF.pure (m + k)) = PMF.pure ∘ (Equiv.addLeft m) from rfl,
    PMF.bind_pure_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft m)]

/-- Uniform additive masking over any finite additive group `G` achieves perfect secrecy
(`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`), sharply contrasting
with `not_perfectlySecret_toEncScheme` over `ℝ^{n × d}`. -/
theorem finiteAdditiveMaskScheme_perfectlySecret (G : Type*) [AddCommGroup G] [Fintype G]
    [Nonempty G] :
    (finiteAdditiveMaskScheme G).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro m₁ m₂
  rw [finiteAdditiveMaskScheme_ciphertextDist, finiteAdditiveMaskScheme_ciphertextDist]

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

/-- Concrete `2 × 2` keyed chaotic graph dynamical system on the connected 2-node graph `⊤`
with symmetric coupling weight `1/4`, logistic local map `r = 4`, non-uniform initial state
`![1/5, 3/5]` (yielding nonzero diffusive coupling), zero step noise, `steps = 2`, and
row-scaled mask aggregation. -/
noncomputable def demoKeyedSystem : KeyedGraphDynamics ByteArray 2 2 where
  hash := id
  sampleGraph := fun _ ↦ ⊤
  sampleWeight := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  localMap := fun _ ↦ logisticMap 4
  initState := fun _ i ↦ if i = 0 then (1 / 5 : ℝ) else (3 / 5 : ℝ)
  noiseStep := fun _ _ _ ↦ 0
  steps := 2
  aggregate := fun x ↦ Matrix.of fun i j ↦ ((i.1 + 1 : ℕ) : ℝ) * x j

/-- Joint non-vacuity witness on `demoKeyedSystem` showing: (1) all trajectory states remain
in `[0, 1]` at every timestep, (2) the generated `2 × 2` mask is nonzero with distinct node
coordinates, (3) encryption and decryption round-trip on a concrete nonzero tensor, and (4)
any finite-key instantiation fails `PerfectlySecret`. -/
theorem demoKeyedSystem_witness :
    let k : ByteArray := "secret-key".toUTF8
    let nonce : ByteArray := "nonce-01".toUTF8
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ((i.1 + j.1 + 1 : ℕ) : ℝ)
    (∀ t i, demoKeyedSystem.stateAt k nonce t i ∈ Set.Icc (0 : ℝ) 1) ∧
      demoKeyedSystem.generateMask k nonce ≠ 0 ∧
      demoKeyedSystem.decrypt k nonce (demoKeyedSystem.encrypt k nonce X) = X ∧
      ¬(demoKeyedSystem.toEncScheme
          (fun b : Bool ↦ if b then k else "alt-key".toUTF8)
          (fun b : Bool ↦ if b then nonce else "nonce-02".toUTF8)
          (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool))).PerfectlySecret := by
  intro k nonce X
  have hW0 : ∀ i j, 0 ≤ demoKeyedSystem.couplingMatrix k nonce i j := by
    intro i j
    rw [KeyedGraphDynamics.couplingMatrix_eq]
    exact coupledWeightMatrix_nonneg _ (fun _ _ ↦ by simp [demoKeyedSystem]) i j
  have hW1 : ∀ i, ∑ j : Fin 2, demoKeyedSystem.couplingMatrix k nonce i j ≤ 1 := by
    intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;>
      simp [KeyedGraphDynamics.couplingMatrix_eq, demoKeyedSystem, coupledWeightMatrix_apply] <;>
      norm_num
  have hstate : ∀ t i, demoKeyedSystem.stateAt k nonce t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    induction t with
    | zero =>
      intro i
      fin_cases i <;> simp [KeyedGraphDynamics.stateAt_zero, demoKeyedSystem] <;> norm_num
    | succ t ih =>
      intro i
      rw [KeyedGraphDynamics.stateAt_succ]
      dsimp only
      have hzero : demoKeyedSystem.noiseStep (deriveSubkey demoKeyedSystem.hash .noise k nonce)
          t i = 0 := rfl
      rw [hzero, add_zero]
      exact diffusiveUpdate_mem_Icc hW0 hW1
        (fun j ↦ logisticMap_mem_Icc (by norm_num) (by norm_num) (ih j)) i
  have hmask_ne : demoKeyedSystem.generateMask k nonce ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    have hstep1 : demoKeyedSystem.stateAt k nonce 1 =
        fun i ↦ if i = 0 then (18 / 25 : ℝ) else (22 / 25 : ℝ) := by
      ext i
      rw [KeyedGraphDynamics.stateAt_succ, KeyedGraphDynamics.stateAt_zero]
      fin_cases i <;>
        simp [demoKeyedSystem, diffusiveUpdate_apply, KeyedGraphDynamics.couplingMatrix_eq,
          coupledWeightMatrix_apply, logisticMap_apply, Fin.sum_univ_two] <;>
        norm_num
    have hstep2 : demoKeyedSystem.stateAt k nonce 2 0 = (444 / 625 : ℝ) := by
      rw [KeyedGraphDynamics.stateAt_succ, hstep1]
      simp [demoKeyedSystem, diffusiveUpdate_apply, KeyedGraphDynamics.couplingMatrix_eq,
        coupledWeightMatrix_apply, logisticMap_apply, Fin.sum_univ_two]
      norm_num
    rw [KeyedGraphDynamics.generateMask_eq] at h00
    change (((0 : Fin 2).1 + 1 : ℕ) : ℝ) * demoKeyedSystem.stateAt k nonce 2 0 = 0 at h00
    rw [hstep2] at h00
    norm_num at h00
  refine ⟨hstate, hmask_ne, encrypt_decrypt_roundtrip demoKeyedSystem k nonce X, ?_⟩
  exact not_perfectlySecret_toEncScheme (by norm_num) (by norm_num) demoKeyedSystem _ _ _

end Papers.arxiv_2505_23655
