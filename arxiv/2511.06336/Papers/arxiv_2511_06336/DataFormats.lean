module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcai Liu, Siwei Chen, Zejun Xiang,
   Shasha Zhang, Xiangyong Zeng, "Enhancing Deep Learning-Based Rotational-XOR Attacks on
   Lightweight Block Ciphers Simon32/64 and Simeck32/64", arXiv:2511.06336,
   https://arxiv.org/abs/2511.06336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2511_06336.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Data Formats, Information-Theoretic Distinguisher Hierarchy, and Sensitivity Tests

This module formalizes the data-format constructions and sensitivity-test identities from
Sections 3, 4, and 6 of `arXiv:2511.06336`:

- **Zero-key backward decryption (`main.tex:274`)**: `zeroKeyDecrypt1` and `zeroKeyDecrypt2`
  implement 1- and 2-round zero-key Feistel decryption, proving `rxDiff_zeroKeyDecrypt1_snd`
  (showing that zero-key 1-round decryption recovers `Δ_R^{(r-1)}` up to the round-key
  RX-difference `Δ_λ(k, k')`).
- **Data formats `𝒟₁` through `𝒟₈` and multi-ciphertext extensions (`main.tex:274, 346-382`)**:
  `formatD1`–`formatD8`, `formatD5Multi` (`𝒟₅²⁸` has `84` components), and `formatD7Multi`
  (`𝒟₇³⁶` has `72` components), together with deterministic bijective equivalence between `𝒟₁`
  and `𝒟₂` and explicit component projections `𝒟₁ → 𝒟₃ → {𝒟₄, 𝒟₅}` and
  `𝒟₅ → {𝒟₆, 𝒟₇, 𝒟₈}` (following Table V at `main.tex:359-371`).
- **Distinguisher accuracy and Bayes-optimal statistical-distance bound (`main.tex:117-139`)**:
  using `Cslib.Probability.PMF.dist_eq` and `Cslib.Probability.PMF.dist_map_le`, we prove that
  every binary distinguisher satisfies `Acc(D) ≤ (1 + dist pReal pRand) / 2` with exact equality
  for the MAP distinguisher, that `𝒟₁` and `𝒟₂` have identical Bayes-optimal distinguishability,
  and that component pruning satisfies the exact data-processing hierarchy.
- **BST and KBST identities (`main.tex:325-330, 603-605`)**:
  `bstType1`–`bstType3`, invariance of `𝒟₄` under left-branch masks, invariance of `rxDiff` under
  rotation-matched masks, and the exact KBST identity `kbstKType1 = kbstKType2 / 2` derived from
  a uniform random single-bit mask `PMF`.
-/

public section

namespace Papers.arxiv_2511_06336

open Cslib
open scoped Cslib.Probability.PMF

/-! ### Zero-Key 1-Round and 2-Round Backward Decryption (`main.tex:274`) -/

/-- One-round Feistel decryption with zero round key (`main.tex:274`). -/
def zeroKeyDecrypt1 {n : ℕ} (f : BitString n → BitString n)
    (c : BitString n × BitString n) : BitString n × BitString n :=
  (feistelEncryptRoundEquiv f 0).symm c

/-- Two-round Feistel decryption with zero round keys (`main.tex:274`). -/
def zeroKeyDecrypt2 {n : ℕ} (f : BitString n → BitString n)
    (c : BitString n × BitString n) : BitString n × BitString n :=
  zeroKeyDecrypt1 f (zeroKeyDecrypt1 f c)

/-- Left branch of `zeroKeyDecrypt1`: `(L, R) ↦ R`. -/
@[simp]
theorem zeroKeyDecrypt1_fst {n : ℕ} (f : BitString n → BitString n)
    (c : BitString n × BitString n) :
    (zeroKeyDecrypt1 f c).1 = c.2 := by
  exact feistelEncryptRoundEquiv_symm_fst f 0 c

/-- Right branch of `zeroKeyDecrypt1`: `(L, R) ↦ L ⊕ f(R)`. -/
@[simp]
theorem zeroKeyDecrypt1_snd {n : ℕ} (f : BitString n → BitString n)
    (c : BitString n × BitString n) :
    (zeroKeyDecrypt1 f c).2 = c.1 + f c.2 := by
  have h := feistelEncryptRoundEquiv_symm_snd f 0 c
  simpa only [zeroKeyDecrypt1, add_zero] using h

/-- Left branch of `zeroKeyDecrypt2`: `(L, R) ↦ L ⊕ f(R)`. -/
@[simp]
theorem zeroKeyDecrypt2_fst {n : ℕ} (f : BitString n → BitString n)
    (c : BitString n × BitString n) :
    (zeroKeyDecrypt2 f c).1 = c.1 + f c.2 := by
  simp only [zeroKeyDecrypt2, zeroKeyDecrypt1_fst, zeroKeyDecrypt1_snd]

/-- Right branch of `zeroKeyDecrypt2`: `(L, R) ↦ R ⊕ f(L ⊕ f(R))`. -/
@[simp]
theorem zeroKeyDecrypt2_snd {n : ℕ} (f : BitString n → BitString n)
    (c : BitString n × BitString n) :
    (zeroKeyDecrypt2 f c).2 = c.2 + f (c.1 + f c.2) := by
  simp only [zeroKeyDecrypt2, zeroKeyDecrypt1_fst, zeroKeyDecrypt1_snd]

/-- Zero-key 1-round decryption recovers the exact previous left branch `prev.1` independently of
the round key `k`, and recovers the previous right branch `prev.2` shifted by `k`. -/
theorem zeroKeyDecrypt1_of_encryptRound {n : ℕ} (f : BitString n → BitString n)
    (k : BitString n) (prev : BitString n × BitString n) :
    (zeroKeyDecrypt1 f (feistelEncryptRoundEquiv f k prev)).1 = prev.1 ∧
    (zeroKeyDecrypt1 f (feistelEncryptRoundEquiv f k prev)).2 = prev.2 + k := by
  simp only [zeroKeyDecrypt1_fst, zeroKeyDecrypt1_snd, feistelEncryptRoundEquiv_fst,
    feistelEncryptRoundEquiv_snd]
  refine ⟨trivial, ?_⟩
  have hself : f prev.1 + f prev.1 = 0 := BitString.add_self (f prev.1)
  calc
    prev.2 + (f prev.1 + k) + f prev.1
        = prev.2 + k + (f prev.1 + f prev.1) := by abel
    _ = prev.2 + k := by rw [hself, add_zero]

/-- **One-round backward RX-difference formula (`main.tex:274`)**:
zero-key 1-round decryption of an `r`-round ciphertext pair recovers the `(r - 1)`-round right
RX-difference up to the round-key RX-difference `Δ_λ(k, k')`. -/
theorem rxDiff_zeroKeyDecrypt1_snd {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (k k' : BitString n) (prev prev' : BitString n × BitString n) :
    rxDiff lam (zeroKeyDecrypt1 f (feistelEncryptRoundEquiv f k prev)).2
        (zeroKeyDecrypt1 f (feistelEncryptRoundEquiv f k' prev')).2 =
      rxDiff lam prev.2 prev'.2 + rxDiff lam k k' := by
  rw [(zeroKeyDecrypt1_of_encryptRound f k prev).2,
    (zeroKeyDecrypt1_of_encryptRound f k' prev').2, rxDiff_add]

/-- When the last round keys are zero (`k₁ = k₁' = 0`), two-round zero-key decryption recovers
the `(r - 2)`-round right RX-difference up to `Δ_λ(k₀, k₀')` (`main.tex:274`). -/
theorem rxDiff_zeroKeyDecrypt2_snd_of_zero_last_key {n : ℕ} (f : BitString n → BitString n)
    (lam : ℕ) (k₀ k₀' : BitString n) (prev2 prev2' : BitString n × BitString n) :
    let c := feistelEncryptRoundEquiv f 0 (feistelEncryptRoundEquiv f k₀ prev2)
    let c' := feistelEncryptRoundEquiv f 0 (feistelEncryptRoundEquiv f k₀' prev2')
    rxDiff lam (zeroKeyDecrypt2 f c).2 (zeroKeyDecrypt2 f c').2 =
      rxDiff lam prev2.2 prev2'.2 + rxDiff lam k₀ k₀' := by
  dsimp only
  have h1 : zeroKeyDecrypt1 f (feistelEncryptRoundEquiv f 0
      (feistelEncryptRoundEquiv f k₀ prev2)) = feistelEncryptRoundEquiv f k₀ prev2 :=
    (feistelEncryptRoundEquiv f 0).symm_apply_apply _
  have h1' : zeroKeyDecrypt1 f (feistelEncryptRoundEquiv f 0
      (feistelEncryptRoundEquiv f k₀' prev2')) = feistelEncryptRoundEquiv f k₀' prev2' :=
    (feistelEncryptRoundEquiv f 0).symm_apply_apply _
  change rxDiff lam (zeroKeyDecrypt1 f (zeroKeyDecrypt1 f _)).2
      (zeroKeyDecrypt1 f (zeroKeyDecrypt1 f _)).2 = _
  rw [h1, h1', rxDiff_zeroKeyDecrypt1_snd]

/-! ### Explicit Data Formats `𝒟₁`–`𝒟₈` and Projections (`main.tex:274, 346-382`) -/

/-- Fundamental 8-component RX data format `𝒟₁` (`main.tex:274, 359`):
`(Δ_L^r, Δ_R^r, C_L^r ⋘ λ, C_R^r ⋘ λ, C'_L^r, C'_R^r, Δ_R^{(r-1)}, Δ̲_R^{(r-2)})`. -/
def formatD1 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) : DataFormat n 8 :=
  fun i =>
    match i.val with
    | 0 => rxDiff lam c.1 c'.1
    | 1 => rxDiff lam c.2 c'.2
    | 2 => rotl lam c.1
    | 3 => rotl lam c.2
    | 4 => c'.1
    | 5 => c'.2
    | 6 => rxDiff lam (zeroKeyDecrypt1 f c).2 (zeroKeyDecrypt1 f c').2
    | _ => rxDiff lam (zeroKeyDecrypt2 f c).2 (zeroKeyDecrypt2 f c').2

/-- Fundamental 4-component RX data format `𝒟₂` (`main.tex:274`):
`(C_L^r ⋘ λ, C_R^r ⋘ λ, C'_L^r, C'_R^r)`. -/
def formatD2 {n : ℕ} (lam : ℕ) (c c' : BitString n × BitString n) : DataFormat n 4 :=
  fun i =>
    match i.val with
    | 0 => rotl lam c.1
    | 1 => rotl lam c.2
    | 2 => c'.1
    | _ => c'.2

/-- Right rotated ciphertext coordinate (`index 1`) of `formatD2`. -/
theorem formatD2_one {n : ℕ} (lam : ℕ) (c c' : BitString n × BitString n) :
    formatD2 lam c c' ⟨1, by omega⟩ = rotl lam c.2 := by
  rfl

/-- Right partner ciphertext coordinate (`index 3`) of `formatD2`. -/
theorem formatD2_three {n : ℕ} (lam : ℕ) (c c' : BitString n × BitString n) :
    formatD2 lam c c' ⟨3, by omega⟩ = c'.2 := by
  rfl

/-- Simplified 5-component data format `𝒟₃` (Table V, `main.tex:361`):
`(Δ_R^r, C_R^r ⋘ λ, C'_R^r, Δ_R^{(r-1)}, Δ̲_R^{(r-2)})`. -/
def formatD3 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) : DataFormat n 5 :=
  fun i =>
    match i.val with
    | 0 => rxDiff lam c.2 c'.2
    | 1 => rotl lam c.2
    | 2 => c'.2
    | 3 => rxDiff lam (zeroKeyDecrypt1 f c).2 (zeroKeyDecrypt1 f c').2
    | _ => rxDiff lam (zeroKeyDecrypt2 f c).2 (zeroKeyDecrypt2 f c').2

/-- 2-component right-ciphertext data format `𝒟₄` (Table V, `main.tex:363`):
`(C_R^r ⋘ λ, C'_R^r)`. -/
def formatD4 {n : ℕ} (lam : ℕ) (c c' : BitString n × BitString n) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => rotl lam c.2
    | _ => c'.2

/-- 3-component RX-difference data format `𝒟₅` (Table V, `main.tex:365`):
`(Δ_R^r, Δ_R^{(r-1)}, Δ̲_R^{(r-2)})`. -/
def formatD5 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) : DataFormat n 3 :=
  fun i =>
    match i.val with
    | 0 => rxDiff lam c.2 c'.2
    | 1 => rxDiff lam (zeroKeyDecrypt1 f c).2 (zeroKeyDecrypt1 f c').2
    | _ => rxDiff lam (zeroKeyDecrypt2 f c).2 (zeroKeyDecrypt2 f c').2

/-- 2-component data format `𝒟₆` (Table V, `main.tex:367`):
`(Δ_R^{(r-1)}, Δ̲_R^{(r-2)})`. -/
def formatD6 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => rxDiff lam (zeroKeyDecrypt1 f c).2 (zeroKeyDecrypt1 f c').2
    | _ => rxDiff lam (zeroKeyDecrypt2 f c).2 (zeroKeyDecrypt2 f c').2

/-- 2-component data format `𝒟₇` (Table V, `main.tex:369`):
`(Δ_R^r, Δ_R^{(r-1)})`. -/
def formatD7 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => rxDiff lam c.2 c'.2
    | _ => rxDiff lam (zeroKeyDecrypt1 f c).2 (zeroKeyDecrypt1 f c').2

/-- 2-component data format `𝒟₈` (Table V, `main.tex:371`):
`(Δ_R^r, Δ̲_R^{(r-2)})`. -/
def formatD8 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => rxDiff lam c.2 c'.2
    | _ => rxDiff lam (zeroKeyDecrypt2 f c).2 (zeroKeyDecrypt2 f c').2

/-- Multi-ciphertext extension `𝒟₅^k` packing `k` pairs into `k * 3` components
(`𝒟₅²⁸` has `84` components, `main.tex:382`). -/
def formatD5Multi {n : ℕ} (k : ℕ) (f : BitString n → BitString n) (lam : ℕ)
    (pairs : Fin k → (BitString n × BitString n) × (BitString n × BitString n)) :
    DataFormat n (k * 3) :=
  multiPairFormat (fun i => formatD5 f lam (pairs i).1 (pairs i).2)

/-- Multi-ciphertext extension `𝒟₇^k` packing `k` pairs into `k * 2` components
(`𝒟₇³⁶` has `72` components, `main.tex:382`). -/
def formatD7Multi {n : ℕ} (k : ℕ) (f : BitString n → BitString n) (lam : ℕ)
    (pairs : Fin k → (BitString n × BitString n) × (BitString n × BitString n)) :
    DataFormat n (k * 2) :=
  multiPairFormat (fun i => formatD7 f lam (pairs i).1 (pairs i).2)

/-- Deterministic projection from `𝒟₁` to `𝒟₂` (retaining coordinates `2, 3, 4, 5`). -/
def projD1ToD2 {n : ℕ} (d : DataFormat n 8) : DataFormat n 4 :=
  fun i =>
    match i.val with
    | 0 => d ⟨2, by omega⟩
    | 1 => d ⟨3, by omega⟩
    | 2 => d ⟨4, by omega⟩
    | _ => d ⟨5, by omega⟩

/-- Deterministic reconstruction of `𝒟₁` from `𝒟₂` via `rotr lam` and zero-key decryption. -/
def liftD2ToD1 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (d : DataFormat n 4) : DataFormat n 8 :=
  formatD1 f lam (rotr lam (d ⟨0, by omega⟩), rotr lam (d ⟨1, by omega⟩))
    (d ⟨2, by omega⟩, d ⟨3, by omega⟩)

/-- Deterministic projection `𝒟₁ → 𝒟₃` removing left-branch components `Δ_L^r, C_L^r ⋘ λ, C'_L^r`
(`main.tex:346, 361`). -/
def projD1ToD3 {n : ℕ} (d : DataFormat n 8) : DataFormat n 5 :=
  fun i =>
    match i.val with
    | 0 => d ⟨1, by omega⟩
    | 1 => d ⟨3, by omega⟩
    | 2 => d ⟨5, by omega⟩
    | 3 => d ⟨6, by omega⟩
    | _ => d ⟨7, by omega⟩

/-- Deterministic projection `𝒟₃ → 𝒟₄` (`main.tex:347, 363`). -/
def projD3ToD4 {n : ℕ} (d : DataFormat n 5) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => d ⟨1, by omega⟩
    | _ => d ⟨2, by omega⟩

/-- Deterministic projection `𝒟₃ → 𝒟₅` removing ciphertext components (`main.tex:347, 365`). -/
def projD3ToD5 {n : ℕ} (d : DataFormat n 5) : DataFormat n 3 :=
  fun i =>
    match i.val with
    | 0 => d ⟨0, by omega⟩
    | 1 => d ⟨3, by omega⟩
    | _ => d ⟨4, by omega⟩

/-- Deterministic projection `𝒟₅ → 𝒟₆` (`main.tex:348, 367`). -/
def projD5ToD6 {n : ℕ} (d : DataFormat n 3) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => d ⟨1, by omega⟩
    | _ => d ⟨2, by omega⟩

/-- Deterministic projection `𝒟₅ → 𝒟₇` (`main.tex:348, 369`). -/
def projD5ToD7 {n : ℕ} (d : DataFormat n 3) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => d ⟨0, by omega⟩
    | _ => d ⟨1, by omega⟩

/-- Deterministic projection `𝒟₅ → 𝒟₈` (`main.tex:348, 371`). -/
def projD5ToD8 {n : ℕ} (d : DataFormat n 3) : DataFormat n 2 :=
  fun i =>
    match i.val with
    | 0 => d ⟨0, by omega⟩
    | _ => d ⟨2, by omega⟩

/-- `projD1ToD2` maps `formatD1` onto `formatD2`. -/
theorem projD1ToD2_formatD1 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    projD1ToD2 (formatD1 f lam c c') = formatD2 lam c c' := by
  funext i
  fin_cases i <;> rfl

/-- `liftD2ToD1` reconstructs `formatD1` losslessly from `formatD2`. -/
theorem liftD2ToD1_formatD2 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    liftD2ToD1 f lam (formatD2 lam c c') = formatD1 f lam c c' := by
  simp only [liftD2ToD1, formatD2, rotr_rotl]

/-- Exact projection `𝒟₁ → 𝒟₃`. -/
theorem projD1ToD3_formatD1 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    projD1ToD3 (formatD1 f lam c c') = formatD3 f lam c c' := by
  funext i
  fin_cases i <;> rfl

/-- Exact projection `𝒟₃ → 𝒟₄`. -/
theorem projD3ToD4_formatD3 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    projD3ToD4 (formatD3 f lam c c') = formatD4 lam c c' := by
  funext i
  fin_cases i <;> rfl

/-- Exact projection `𝒟₃ → 𝒟₅`. -/
theorem projD3ToD5_formatD3 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    projD3ToD5 (formatD3 f lam c c') = formatD5 f lam c c' := by
  funext i
  fin_cases i <;> rfl

/-- Exact projection `𝒟₅ → 𝒟₆`. -/
theorem projD5ToD6_formatD5 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    projD5ToD6 (formatD5 f lam c c') = formatD6 f lam c c' := by
  funext i
  fin_cases i <;> rfl

/-- Exact projection `𝒟₅ → 𝒟₇`. -/
theorem projD5ToD7_formatD5 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    projD5ToD7 (formatD5 f lam c c') = formatD7 f lam c c' := by
  funext i
  fin_cases i <;> rfl

/-- Exact projection `𝒟₅ → 𝒟₈`. -/
theorem projD5ToD8_formatD5 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (c c' : BitString n × BitString n) :
    projD5ToD8 (formatD5 f lam c c') = formatD8 f lam c c' := by
  funext i
  fin_cases i <;> rfl

/-! ### Distinguisher Accuracy, Bayes-Optimal Bound, and Format Hierarchy (`main.tex:117-139`) -/

/-- True Positive Rate (TPR) of a binary distinguisher `D` on a real distribution `pReal`
(`main.tex:117, 472`). -/
noncomputable def distinguisherTPR {α : Type*} [Fintype α] (pReal : PMF α) (D : α → Bool) : ℝ :=
  ∑ x : α, if D x = true then (pReal x).toReal else 0

/-- True Negative Rate (TNR) of a binary distinguisher `D` on a random distribution `pRand`
(`main.tex:117, 472`). -/
noncomputable def distinguisherTNR {α : Type*} [Fintype α] (pRand : PMF α) (D : α → Bool) : ℝ :=
  ∑ x : α, if D x = false then (pRand x).toReal else 0

/-- Balanced classification accuracy `Acc = (TPR + TNR) / 2` of a binary distinguisher
(`main.tex:117-139, 472-480`). -/
noncomputable def distinguisherAccuracy {α : Type*} [Fintype α]
    (pReal pRand : PMF α) (D : α → Bool) : ℝ :=
  (distinguisherTPR pReal D + distinguisherTNR pRand D) / 2

private theorem sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have htsum : ∑' x : α, p x = 1 := p.tsum_coe
  rw [tsum_fintype] at htsum
  have hfin : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ := fun x _ => p.apply_ne_top x
  have htoReal := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum hfin, ENNReal.toReal_one] at htoReal
  exact htoReal

/-- Exact formula expressing `Acc(D)` as `(1 + advantage) / 2`. -/
theorem distinguisherAccuracy_eq {α : Type*} [Fintype α]
    (pReal pRand : PMF α) (D : α → Bool) :
    distinguisherAccuracy pReal pRand D =
      (1 + ∑ x : α, if D x = true then (pReal x).toReal - (pRand x).toReal else 0) / 2 := by
  have hsumRand : ∑ x : α, (pRand x).toReal = 1 := sum_pmf_toReal_eq_one pRand
  have htnr : distinguisherTNR pRand D =
      1 - ∑ x : α, if D x = true then (pRand x).toReal else 0 := by
    have hsplit :
        (∑ x : α, if D x = true then (pRand x).toReal else 0) +
          (∑ x : α, if D x = false then (pRand x).toReal else 0) =
        ∑ x : α, (pRand x).toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases D x <;> simp
    rw [distinguisherTNR]
    linarith
  have hdiff :
      distinguisherTPR pReal D - ∑ x : α, (if D x = true then (pRand x).toReal else 0) =
        ∑ x : α, if D x = true then (pReal x).toReal - (pRand x).toReal else 0 := by
    rw [distinguisherTPR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases D x <;> simp
  rw [distinguisherAccuracy, htnr]
  linarith

/-- **Bayes-optimal accuracy upper bound**: for every binary distinguisher `D`,
`Acc(D) ≤ (1 + dist pReal pRand) / 2`, where `dist` is the statistical (total-variation)
distance from `Cslib.Probability.StatisticalDistance`. -/
theorem distinguisherAccuracy_le_bayesOptimal {α : Type*} [Fintype α]
    (pReal pRand : PMF α) (D : α → Bool) :
    distinguisherAccuracy pReal pRand D ≤ (1 + dist pReal pRand) / 2 := by
  rw [distinguisherAccuracy_eq, Cslib.Probability.PMF.dist_eq]
  have hzero : ∑ x : α, ((pReal x).toReal - (pRand x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_pmf_toReal_eq_one, sum_pmf_toReal_eq_one, sub_self]
  have hdouble :
      2 * (∑ x : α, if D x = true then (pReal x).toReal - (pRand x).toReal else 0) =
        ∑ x : α, if D x = true
          then (pReal x).toReal - (pRand x).toReal
          else -((pReal x).toReal - (pRand x).toReal) := by
    have h1 :
        (∑ x : α, if D x = true then (pReal x).toReal - (pRand x).toReal else 0) +
          (∑ x : α, if D x = true then 0 else (pReal x).toReal - (pRand x).toReal) = 0 := by
      rw [← Finset.sum_add_distrib]
      convert hzero using 2 with x
      cases D x <;> simp
    have h2 :
        (∑ x : α, if D x = true then (pReal x).toReal - (pRand x).toReal else 0) -
          (∑ x : α, if D x = true then 0 else (pReal x).toReal - (pRand x).toReal) =
        ∑ x : α, if D x = true
          then (pReal x).toReal - (pRand x).toReal
          else -((pReal x).toReal - (pRand x).toReal) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases D x <;> simp
    linarith
  have hle :
      (∑ x : α, if D x = true
          then (pReal x).toReal - (pRand x).toReal
          else -((pReal x).toReal - (pRand x).toReal)) ≤
        ∑ x : α, |(pReal x).toReal - (pRand x).toReal| := by
    refine Finset.sum_le_sum fun x _ => ?_
    cases D x
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_le_abs]
    · simp only [↓reduceIte, le_abs_self]
  linarith

/-- **Bayes-optimal achievability**: the MAP distinguisher
`x ↦ decide ((pRand x).toReal ≤ (pReal x).toReal)` achieves exact accuracy
`(1 + dist pReal pRand) / 2`. -/
theorem exists_bayesOptimal_distinguisher {α : Type*} [Fintype α]
    (pReal pRand : PMF α) :
    ∃ D : α → Bool, distinguisherAccuracy pReal pRand D = (1 + dist pReal pRand) / 2 := by
  classical
  refine ⟨fun x => decide ((pRand x).toReal ≤ (pReal x).toReal), ?_⟩
  rw [distinguisherAccuracy_eq, Cslib.Probability.PMF.dist_eq]
  have hzero : ∑ x : α, ((pReal x).toReal - (pRand x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_pmf_toReal_eq_one, sum_pmf_toReal_eq_one, sub_self]
  have hEq :
      2 * (∑ x : α,
          if decide ((pRand x).toReal ≤ (pReal x).toReal) = true
          then (pReal x).toReal - (pRand x).toReal else 0) =
        ∑ x : α, |(pReal x).toReal - (pRand x).toReal| := by
    have hsplit :
        (∑ x : α,
          if decide ((pRand x).toReal ≤ (pReal x).toReal) = true
          then (pReal x).toReal - (pRand x).toReal else 0) +
        (∑ x : α,
          if decide ((pRand x).toReal ≤ (pReal x).toReal) = true
          then 0 else (pReal x).toReal - (pRand x).toReal) = 0 := by
      rw [← Finset.sum_add_distrib]
      convert hzero using 2 with x
      by_cases h : (pRand x).toReal ≤ (pReal x).toReal <;> simp [h]
    have hsub :
        (∑ x : α,
          if decide ((pRand x).toReal ≤ (pReal x).toReal) = true
          then (pReal x).toReal - (pRand x).toReal else 0) -
        (∑ x : α,
          if decide ((pRand x).toReal ≤ (pReal x).toReal) = true
          then 0 else (pReal x).toReal - (pRand x).toReal) =
        ∑ x : α, |(pReal x).toReal - (pRand x).toReal| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : (pRand x).toReal ≤ (pReal x).toReal
      · simp only [h, decide_true, ↓reduceIte, sub_zero]
        exact (abs_of_nonneg (sub_nonneg.mpr h)).symm
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_sub]
        exact (abs_of_neg (sub_neg.mpr (lt_of_not_ge h))).symm
    linarith
  linarith

private theorem dist_map_factor_le {α β γ : Type*} [Fintype β] [Fintype γ]
    (pReal pRand : PMF α) (g : α → β) (h : α → γ) (π : β → γ)
    (hcomm : ∀ x, π (g x) = h x) :
    dist (pReal.map h) (pRand.map h) ≤ dist (pReal.map g) (pRand.map g) := by
  have hcomp : π ∘ g = h := funext hcomm
  have hm1 : (pReal.map g).map π = pReal.map h := by
    rw [PMF.map_comp, hcomp]
  have hm2 : (pRand.map g).map π = pRand.map h := by
    rw [PMF.map_comp, hcomp]
  rw [← hm1, ← hm2]
  exact Cslib.Probability.PMF.dist_map_le _ _ π

/-- **Information-theoretic equivalence of `𝒟₁` and `𝒟₂` (`main.tex:274`)**:
because `𝒟₁` and `𝒟₂` are deterministic bijective transforms of one another, they induce the
exact same statistical distance (and hence identical Bayes-optimal distinguisher accuracy). -/
theorem dist_formatD1_eq_formatD2 {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (pReal pRand : PMF ((BitString n × BitString n) × (BitString n × BitString n))) :
    dist (pReal.map fun q => formatD1 f lam q.1 q.2)
        (pRand.map fun q => formatD1 f lam q.1 q.2) =
      dist (pReal.map fun q => formatD2 lam q.1 q.2)
        (pRand.map fun q => formatD2 lam q.1 q.2) := by
  exact le_antisymm
    (dist_map_factor_le pReal pRand _ _ (liftD2ToD1 f lam)
      (fun q => liftD2ToD1_formatD2 f lam q.1 q.2))
    (dist_map_factor_le pReal pRand _ _ projD1ToD2
      (fun q => projD1ToD2_formatD1 f lam q.1 q.2))

/-- **Data-processing hierarchy for Table V pruning (`main.tex:346-378`)**:
pruning components from `𝒟₁` to `𝒟₃`, from `𝒟₃` to `𝒟₄` or `𝒟₅`, and from `𝒟₅` to `𝒟₆`, `𝒟₇`,
or `𝒟₈` can never increase the statistical distance between real and random distributions. -/
theorem dist_format_pruning_hierarchy {n : ℕ} (f : BitString n → BitString n) (lam : ℕ)
    (pReal pRand : PMF ((BitString n × BitString n) × (BitString n × BitString n))) :
    dist (pReal.map fun q => formatD3 f lam q.1 q.2)
        (pRand.map fun q => formatD3 f lam q.1 q.2) ≤
      dist (pReal.map fun q => formatD1 f lam q.1 q.2)
        (pRand.map fun q => formatD1 f lam q.1 q.2) ∧
    dist (pReal.map fun q => formatD4 lam q.1 q.2)
        (pRand.map fun q => formatD4 lam q.1 q.2) ≤
      dist (pReal.map fun q => formatD3 f lam q.1 q.2)
        (pRand.map fun q => formatD3 f lam q.1 q.2) ∧
    dist (pReal.map fun q => formatD5 f lam q.1 q.2)
        (pRand.map fun q => formatD5 f lam q.1 q.2) ≤
      dist (pReal.map fun q => formatD3 f lam q.1 q.2)
        (pRand.map fun q => formatD3 f lam q.1 q.2) ∧
    dist (pReal.map fun q => formatD6 f lam q.1 q.2)
        (pRand.map fun q => formatD6 f lam q.1 q.2) ≤
      dist (pReal.map fun q => formatD5 f lam q.1 q.2)
        (pRand.map fun q => formatD5 f lam q.1 q.2) ∧
    dist (pReal.map fun q => formatD7 f lam q.1 q.2)
        (pRand.map fun q => formatD7 f lam q.1 q.2) ≤
      dist (pReal.map fun q => formatD5 f lam q.1 q.2)
        (pRand.map fun q => formatD5 f lam q.1 q.2) ∧
    dist (pReal.map fun q => formatD8 f lam q.1 q.2)
        (pRand.map fun q => formatD8 f lam q.1 q.2) ≤
      dist (pReal.map fun q => formatD5 f lam q.1 q.2)
        (pRand.map fun q => formatD5 f lam q.1 q.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dist_map_factor_le pReal pRand _ _ projD1ToD3
      (fun q => projD1ToD3_formatD1 f lam q.1 q.2)
  · exact dist_map_factor_le pReal pRand _ _ projD3ToD4
      (fun q => projD3ToD4_formatD3 f lam q.1 q.2)
  · exact dist_map_factor_le pReal pRand _ _ projD3ToD5
      (fun q => projD3ToD5_formatD3 f lam q.1 q.2)
  · exact dist_map_factor_le pReal pRand _ _ projD5ToD6
      (fun q => projD5ToD6_formatD5 f lam q.1 q.2)
  · exact dist_map_factor_le pReal pRand _ _ projD5ToD7
      (fun q => projD5ToD7_formatD5 f lam q.1 q.2)
  · exact dist_map_factor_le pReal pRand _ _ projD5ToD8
      (fun q => projD5ToD8_formatD5 f lam q.1 q.2)

/-! ### Bit Sensitivity Test (BST) and Key Bit Sensitivity Test (KBST) (`main.tex:325-330`) -/

/-- Single-bit mask with `true` exclusively at bit position `pos` (`main.tex:328, 603`). -/
def singleBitMask {n : ℕ} (pos : Fin n) : BitString n :=
  fun i => decide (i = pos)

/-- `singleBitMask pos` has Hamming weight `1`. -/
theorem hammingNorm_singleBitMask {n : ℕ} (pos : Fin n) :
    hammingNorm (singleBitMask pos) = 1 := by
  have h0bool : (0 : Bool) = false := rfl
  simp only [hammingNorm, singleBitMask, h0bool]
  have hfilt : (Finset.univ.filter fun i : Fin n => decide (i = pos) ≠ false) = {pos} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h : i = pos <;> simp [h]
  rw [hfilt, Finset.card_singleton]

/-- BST `TYPE1` masking (`main.tex:328`): XOR a `2n`-bit mask `(mL, mR)` only with `C`. -/
def bstType1 {n : ℕ} (mask : BitString n × BitString n)
    (pair : (BitString n × BitString n) × (BitString n × BitString n)) :
    (BitString n × BitString n) × (BitString n × BitString n) :=
  ((pair.1.1 + mask.1, pair.1.2 + mask.2), pair.2)

/-- BST `TYPE2` masking (`main.tex:328`): XOR a `2n`-bit mask `(mL, mR)` only with `C'`. -/
def bstType2 {n : ℕ} (mask : BitString n × BitString n)
    (pair : (BitString n × BitString n) × (BitString n × BitString n)) :
    (BitString n × BitString n) × (BitString n × BitString n) :=
  (pair.1, (pair.2.1 + mask.1, pair.2.2 + mask.2))

/-- BST `TYPE3` masking (`main.tex:328`): XOR a `2n`-bit mask `(mL, mR)` with both `C` and `C'`. -/
def bstType3 {n : ℕ} (mask : BitString n × BitString n)
    (pair : (BitString n × BitString n) × (BitString n × BitString n)) :
    (BitString n × BitString n) × (BitString n × BitString n) :=
  ((pair.1.1 + mask.1, pair.1.2 + mask.2), (pair.2.1 + mask.1, pair.2.2 + mask.2))

/-- Any left-branch BST mask `(mL, 0)` of `TYPE1`, `TYPE2`, or `TYPE3` leaves `formatD4`
completely unchanged (`main.tex:341, 363`). -/
theorem formatD4_bst_left_invariant {n : ℕ} (lam : ℕ) (mL : BitString n)
    (c c' : BitString n × BitString n) :
    let q1 := bstType1 (mL, 0) (c, c')
    let q2 := bstType2 (mL, 0) (c, c')
    let q3 := bstType3 (mL, 0) (c, c')
    formatD4 lam q1.1 q1.2 = formatD4 lam c c' ∧
    formatD4 lam q2.1 q2.2 = formatD4 lam c c' ∧
    formatD4 lam q3.1 q3.2 = formatD4 lam c c' := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i
    fin_cases i <;>
      simp only [bstType1, bstType2, bstType3, formatD4, add_zero]

/-- Rotation-matched masking `(x ⊕ m, x' ⊕ (m ⋘ λ))` leaves the RX-difference `Δ_λ(x, x')`
strictly invariant. -/
theorem rxDiff_matched_mask_invariant {n : ℕ} (lam : ℕ) (m x x' : BitString n) :
    rxDiff lam (x + m) (x' + rotl lam m) = rxDiff lam x x' := by
  rw [rxDiff_add, rxDiff_eq_rotl_add lam m (rotl lam m), BitString.add_self, add_zero]

/-- Uniform random single-bit KBST `KTYPE1` mask distribution at bit position `pos`
(`main.tex:603-604`): chooses `0` or `singleBitMask pos` uniformly at random. -/
noncomputable def kbstKType1MaskPMF {n : ℕ} (pos : Fin n) : PMF (BitString n) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => if b then singleBitMask pos else 0

/-- Expected masked accuracy under `KTYPE1` equals `(acc 0 + acc (singleBitMask pos)) / 2`. -/
theorem kbstKType1_expected_accuracy {n : ℕ} (pos : Fin n) (acc : BitString n → ℝ) :
    ∑ m : BitString n, (kbstKType1MaskPMF pos m).toReal * acc m =
      (acc 0 + acc (singleBitMask pos)) / 2 := by
  have hne : singleBitMask pos ≠ 0 := by
    intro h
    have h1 := hammingNorm_singleBitMask pos
    rw [h, hammingNorm_zero] at h1
    omega
  have hval : ∀ m : BitString n,
      (kbstKType1MaskPMF pos m).toReal =
        if m = 0 then (1 / 2 : ℝ) else if m = singleBitMask pos then (1 / 2 : ℝ) else 0 := by
    intro m
    simp only [kbstKType1MaskPMF, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
    rw [tsum_fintype, Fintype.sum_bool]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, hne.symm, zero_add]
      norm_num
    · by_cases hm1 : m = singleBitMask pos
      · subst hm1
        simp [hm0]
      · simp [hm0, hm1]
  simp only [hval]
  have hsum :
      (∑ m : BitString n,
        (if m = 0 then (1 / 2 : ℝ)
          else if m = singleBitMask pos then (1 / 2 : ℝ) else 0) * acc m) =
      (1 / 2 : ℝ) * acc 0 + (1 / 2 : ℝ) * acc (singleBitMask pos) := by
    have hterm : ∀ m : BitString n,
        (if m = 0 then (1 / 2 : ℝ)
          else if m = singleBitMask pos then (1 / 2 : ℝ) else 0) * acc m =
        (if m = 0 then (1 / 2 : ℝ) * acc 0 else 0) +
          (if m = singleBitMask pos then (1 / 2 : ℝ) * acc (singleBitMask pos) else 0) := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0; simp [hne.symm]
      · by_cases hm1 : m = singleBitMask pos
        · subst hm1; simp [hm0]
        · simp [hm0, hm1]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  rw [hsum]
  ring

/-- KBST `KTYPE1` sensitivity at bit position `pos` (`main.tex:603-604`):
difference between unmasked accuracy `acc 0` and expected accuracy under `kbstKType1MaskPMF`. -/
noncomputable def kbstKType1 {n : ℕ} (acc : BitString n → ℝ) (pos : Fin n) : ℝ :=
  acc 0 - ∑ m : BitString n, (kbstKType1MaskPMF pos m).toReal * acc m

/-- KBST `KTYPE2` sensitivity at bit position `pos` (`main.tex:604`):
difference between unmasked accuracy `acc 0` and accuracy under constant flip `singleBitMask`. -/
def kbstKType2 {n : ℕ} (acc : BitString n → ℝ) (pos : Fin n) : ℝ :=
  acc 0 - acc (singleBitMask pos)

/-- **Exact KBST `KTYPE1`–`KTYPE2` identity (`main.tex:603-604`)**:
for any distinguisher accuracy function `acc` and key-bit position `pos`, the random-mask
sensitivity `KTYPE1` equals exactly half the constant-flip sensitivity `KTYPE2`. -/
theorem kbst_ktype1_eq_half_ktype2 {n : ℕ} (acc : BitString n → ℝ) (pos : Fin n) :
    kbstKType1 acc pos = kbstKType2 acc pos / 2 := by
  rw [kbstKType1, kbstKType2, kbstKType1_expected_accuracy]
  ring

end Papers.arxiv_2511_06336
