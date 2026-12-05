module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptively Secure Distributed
   Broadcast Encryption with Linear-Size Public Parameters", arXiv:2505.17527,
   https://arxiv.org/abs/2505.17527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17527.CompositeBilinearGroup
public import Papers.arxiv_2505_17527.Primitives
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fin.Rev
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructions of `DBE_SS` and `DBE_AD` and Correctness Proofs

This module formalizes Section 4 of Kwangsu Lee, *Adaptively Secure Distributed Broadcast
Encryption with Linear-Size Public Parameters* (`arXiv:2505.17527`, `main.tex:596-763`):

* Section 4.1 (`sec:dbe-ss-scheme`, `main.tex:601-696`): the composite-order bilinear group
  semi-static DBE scheme `dbeSS`, with `O(1)` user secret keys, `O(1)` ciphertext headers,
  `O(L)` user public keys, and `O(L)` public parameters, together with honest-key validity,
  unconditional honest-key correctness, `IsValid`-key correctness under the non-degeneracy
  condition `crt₁ α ≠ 0 ∧ Y_L ≠ 1`, and a concrete counterexample at `α = 0` documenting the
  boundary condition on `IsValid`.
* Section 4.2 (`sec:dbe-ad-scheme`, `main.tex:697-763`): the Gentry–Waters generic conversion
  `gwTransform` lifting any `2L`-user DBE scheme and SKE scheme to an `L`-user adaptively secure
  DBE scheme `dbeAD`, together with its validity preservation and correctness proofs.

## Main definitions

* `Papers.arxiv_2505_17527.DBESSPublicParams`, `DBESSUserSecretKey`, `DBESSUserPublicKey`,
  `DBESSCiphertextHeader`, and `dbeSS`: the semi-static DBE construction (`main.tex:611-674`).
* `Papers.arxiv_2505_17527.gwSlot`, `DBEADUserSecretKey`, `DBEADUserPublicKey`, `DBEADHeader`,
  `gwTransform`, and `dbeAD`: the Gentry–Waters adaptive DBE construction (`main.tex:705-759`).

## Main results

* `Papers.arxiv_2505_17527.dbeSS_isValid_honest`: honestly generated keys pass `IsValid`.
* `Papers.arxiv_2505_17527.dbeSS_honestCorrect`: unconditional correctness for honest keys
  (`main.tex:676-695`).
* `Papers.arxiv_2505_17527.dbeSS_validKeyCorrect_of_nonzero`: correctness for all `IsValid`
  public keys whenever `crt₁ α ≠ 0` and `Y_L ≠ 1`.
* `Papers.arxiv_2505_17527.dbeSS_validKeyCorrect_counterexample`: concrete counterexample
  showing `IsValid` does not force correctness when `α = 0`.
* `Papers.arxiv_2505_17527.gwTransform_honestCorrect`, `gwTransform_validKeyCorrect`:
  correctness of `DBE_AD` from correctness of `DBE_SS` and `SKE` (`main.tex:761-762`).
-/

public section

namespace Papers.arxiv_2505_17527

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Index Arithmetic Helpers for `DBE_SS` -/

/-- The 0-based index in `Fin (2 * L)` corresponding to 1-based `L + 1 - i` for `i : Fin L`. -/
@[expose] def revIdx {L : ℕ} (i : Fin L) : Fin (2 * L) := ⟨L - 1 - i.val, by omega⟩

/-- `revIdx i` is never the omitted index `L` (1-based `L + 1`). -/
theorem revIdx_ne_L {L : ℕ} (i : Fin L) : (revIdx i).val ≠ L := by
  simp only [revIdx]; omega

/-- The 0-based index `L - 1` in `Fin (2 * L)` corresponding to 1-based `L`. -/
@[expose] def lastIdx {L : ℕ} (hL : 0 < L) : Fin (2 * L) := ⟨L - 1, by omega⟩

/-- `lastIdx hL` is never the omitted index `L`. -/
theorem lastIdx_ne_L {L : ℕ} (hL : 0 < L) : (lastIdx hL).val ≠ L := by
  simp only [lastIdx]; omega

/-- The 0-based index in `Fin (2 * L)` corresponding to 1-based `k` for `k : Fin L`. -/
@[expose] def lowerIdx {L : ℕ} (k : Fin L) : Fin (2 * L) := ⟨k.val, by omega⟩

/-- Value of `lowerIdx k`. -/
theorem lowerIdx_val {L : ℕ} (k : Fin L) : (lowerIdx k).val = k.val :=
  rfl

/-- `lowerIdx k` is never the omitted index `L`. -/
theorem lowerIdx_ne_L {L : ℕ} (k : Fin L) : (lowerIdx k).val ≠ L := by
  simp only [lowerIdx]; omega

/-- The 0-based index in `Fin (2 * L)` corresponding to 1-based `L + 1 - i + j` for `i, j : Fin L`.
-/
@[expose] def decIdx {L : ℕ} (i j : Fin L) : Fin (2 * L) := ⟨L - i.val + j.val, by omega⟩

/-- For `j ≠ i`, `decIdx i j` is never the omitted index `L`. -/
theorem decIdx_ne_L {L : ℕ} {i j : Fin L} (hji : j ≠ i) : (decIdx i j).val ≠ L := by
  simp only [decIdx]
  intro heq
  apply hji
  ext
  omega

/-- The 0-based index in `Fin (2 * L)` corresponding to 1-based `k + i` for `i, k : Fin L`. -/
@[expose] def shiftIdx {L : ℕ} (i k : Fin L) : Fin (2 * L) := ⟨k.val + i.val + 1, by omega⟩

/-- Value of `shiftIdx i k`. -/
theorem shiftIdx_val {L : ℕ} (i k : Fin L) : (shiftIdx i k).val = k.val + i.val + 1 :=
  rfl

/-- For `k ≠ Fin.rev i`, `shiftIdx i k` is never the omitted index `L`. -/
theorem shiftIdx_ne_L {L : ℕ} {i k : Fin L} (hk : k ≠ Fin.rev i) : (shiftIdx i k).val ≠ L := by
  simp only [shiftIdx]
  intro heq
  apply hk
  ext
  simp only [Fin.val_rev]
  omega

/-- The omitted index `L` in `Fin (2 * L)` corresponding to 1-based `L + 1`. -/
@[expose] def omittedIdx {L : ℕ} (hL : 0 < L) : Fin (2 * L) := ⟨L, by omega⟩

/-! ### Section 4.1: Semi-Static Construction (`DBE_SS`) -/

/-- Public parameters `PP` of `DBE_SS` (`main.tex:625-632`):
`(g = g₁, Y = g₃, {A_k}_{1 ≤ k ≤ L}, {U_k}_{1 ≤ k ≠ L+1 ≤ 2L}, Ω = e(g, U_{L+1}), H)`.
Linear size `O(L)` in the number of users `L`. -/
structure DBESSPublicParams (BG : CompositeBilinearGroup) (L : ℕ) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) where
  /-- Generator `g = g₁` of `G_{p₁}`. -/
  g : BG.G
  /-- Generator `Y = g₃` of `G_{p₃}`. -/
  Y : BG.G
  /-- Elements `A_k = g^{α^k}` for `1 ≤ k ≤ L` (0-indexed as `k : Fin L`). -/
  A : Fin L → BG.G
  /-- Elements `U_m` for `1 ≤ m ≠ L + 1 ≤ 2L` (0-indexed with `m.val ≠ L`). -/
  U : {m : Fin (2 * L) // m.val ≠ L} → BG.G
  /-- Pairing target `Ω = e(g, U_{L+1})`. -/
  Omega : BG.GT
  /-- Seed specifying the pairwise independent hash function `H : GT → {0, 1}^λ`. -/
  hashSeed : H.Seed

/-- Extended array `A_0, A_1, ..., A_L` with `A_0 = g` (`main.tex:648`). -/
def DBESSPublicParams.AExt {BG : CompositeBilinearGroup} {L secParam : ℕ}
    {H : PairwiseIndependentHashFamily BG.GT (BitString secParam)}
    (pp : DBESSPublicParams BG L H) (k : Fin (L + 1)) : BG.G :=
  if hk : k.val = 0 then pp.g else pp.A ⟨k.val - 1, by omega⟩

/-- Constant-size user secret key `USK_i = (K_i)` of `DBE_SS` (`main.tex:638`). -/
structure DBESSUserSecretKey (BG : CompositeBilinearGroup) where
  /-- Single group element `K_i = U_{L+1-i}^{γ_i} Y_{L+1-i}`. -/
  K : BG.G

/-- Linear-size user public key `UPK_i = (V_i, {V_{i,k}}_{k ≠ L+1-i})` of `DBE_SS`
(`main.tex:639-642`). -/
structure DBESSUserPublicKey (BG : CompositeBilinearGroup) (L : ℕ) where
  /-- Group element `V_i = g^{γ_i}`. -/
  V : BG.G
  /-- Group elements `V_{i,k} = U_k^{γ_i} Y_k` for `1 ≤ k ≠ L + 1 - i ≤ L` (`none` at `L+1-i`). -/
  Vk : Fin L → Option BG.G

/-- Constant-size ciphertext header `CH = (C₁, C₂)` of `DBE_SS` (`main.tex:655-659`). -/
structure DBESSCiphertextHeader (BG : CompositeBilinearGroup) where
  /-- First header element `C₁ = g^t`. -/
  C₁ : BG.G
  /-- Second header element `C₂ = (∏_{j ∈ S} A_j V_j)^t`. -/
  C₂ : BG.G

/-- Build `DBESSPublicParams` deterministically from secret `α`, full `UL` list, and hash seed. -/
@[expose] def mkDBESSPublicParams (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) :
    DBESSPublicParams BG L H where
  g := BG.g₁
  Y := BG.g₃
  A := fun k ↦ BG.gpow BG.g₁ (α ^ (k.val + 1))
  U := fun m ↦ UL m.1
  Omega := BG.e BG.g₁ (UL (omittedIdx hL))
  hashSeed := seed

/-- `g` projection of `mkDBESSPublicParams`. -/
theorem mkDBESSPublicParams_g (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) :
    (mkDBESSPublicParams BG hL H α UL seed).g = BG.g₁ :=
  rfl

/-- `A` projection of `mkDBESSPublicParams`. -/
theorem mkDBESSPublicParams_A (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) :
    (mkDBESSPublicParams BG hL H α UL seed).A = fun k ↦ BG.gpow BG.g₁ (α ^ (k.val + 1)) :=
  rfl

/-- `U` projection of `mkDBESSPublicParams`. -/
theorem mkDBESSPublicParams_U (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) :
    (mkDBESSPublicParams BG hL H α UL seed).U = fun m ↦ UL m.1 :=
  rfl

/-- `Omega` projection of `mkDBESSPublicParams`. -/
theorem mkDBESSPublicParams_Omega (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) :
    (mkDBESSPublicParams BG hL H α UL seed).Omega = BG.e BG.g₁ (UL (omittedIdx hL)) :=
  rfl

/-- `hashSeed` projection of `mkDBESSPublicParams`. -/
theorem mkDBESSPublicParams_hashSeed (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) :
    (mkDBESSPublicParams BG hL H α UL seed).hashSeed = seed :=
  rfl

/-- Congruence lemma for `mkDBESSPublicParams`: equality depends only on `crt₁ α`, `UL` away from
`omittedIdx`, and `e(g₁, UL (omittedIdx))`. -/
theorem mkDBESSPublicParams_congr (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    {α₁ α₂ : ZMod BG.N} (hα : BG.crt₁ α₁ = BG.crt₁ α₂)
    {UL₁ UL₂ : Fin (2 * L) → BG.G}
    (hU : ∀ m : Fin (2 * L), m.val ≠ L → UL₁ m = UL₂ m)
    (hOm : BG.e BG.g₁ (UL₁ (omittedIdx hL)) = BG.e BG.g₁ (UL₂ (omittedIdx hL)))
    (seed : H.Seed) :
    mkDBESSPublicParams BG hL H α₁ UL₁ seed = mkDBESSPublicParams BG hL H α₂ UL₂ seed := by
  simp only [mkDBESSPublicParams]
  congr 1
  · funext k
    rw [BG.gpow_eq_pow_crt₁ BG.g₁_mem_Gp₁, BG.gpow_eq_pow_crt₁ BG.g₁_mem_Gp₁, map_pow, map_pow, hα]
  · funext m
    exact hU m.1 m.2

/-- `AExt` of `mkDBESSPublicParams` equals `g₁ ^ (α ^ k)` for all `k : Fin (L + 1)`. -/
theorem mkDBESSPublicParams_AExt (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) (k : Fin (L + 1)) :
    (mkDBESSPublicParams BG hL H α UL seed).AExt k = BG.gpow BG.g₁ (α ^ k.val) := by
  unfold DBESSPublicParams.AExt mkDBESSPublicParams
  split_ifs with hk
  · simp [hk]
  · dsimp only
    have hsub : k.val - 1 + 1 = k.val := by omega
    rw [hsub]

/-- `DBE_SS.Setup(1^λ, 1^L)` (`main.tex:612-632`). -/
@[expose] noncomputable def dbeSSSetup (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) :
    PMF (DBESSPublicParams BG L H) :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin fun _ : Fin (2 * L) ↦ BG.uniformGp₃).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).map fun seed ↦
    let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
    mkDBESSPublicParams BG hL H α UL seed

/-- Expansion of `dbeSSSetup` as nested random draws. -/
theorem dbeSSSetup_eq_bind (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) :
    dbeSSSetup BG L hL H =
      BG.uniformZN.bind fun α ↦
      BG.uniformGp₁.bind fun u ↦
      (sampleFin fun _ : Fin (2 * L) ↦ BG.uniformGp₃).bind fun Y ↦
      (PMF.uniformOfFintype H.Seed).map fun seed ↦
        let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
        mkDBESSPublicParams BG hL H α UL seed :=
  rfl

/-- `DBE_SS.GenKey(i, PP)` (`main.tex:634-643`). -/
@[expose] noncomputable def dbeSSGenKey (BG : CompositeBilinearGroup) {L secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (i : Fin L) (pp : DBESSPublicParams BG L H) :
    PMF (DBESSUserSecretKey BG × DBESSUserPublicKey BG L) :=
  BG.uniformZN.bind fun γ ↦
  (sampleFin fun _ : Fin L ↦ BG.uniformGp₃).map fun Y ↦
    let usk : DBESSUserSecretKey BG :=
      ⟨BG.gpow (pp.U ⟨revIdx i, revIdx_ne_L i⟩) γ * Y (Fin.rev i)⟩
    let upk : DBESSUserPublicKey BG L :=
      ⟨BG.gpow pp.g γ, fun k ↦
        if k = Fin.rev i then none
        else some (BG.gpow (pp.U ⟨lowerIdx k, lowerIdx_ne_L k⟩) γ * Y k)⟩
    (usk, upk)

/-- `DBE_SS.IsValid(j, UPK_j, PP)` (`main.tex:645-649`). Checks
`e(V_j, U_L) = e(A_{L - k}, V_{j,k})` for all `k ∈ {1, ..., L} \ {L + 1 - j}`. -/
@[expose] def dbeSSIsValid (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (j : Fin L) (upk : DBESSUserPublicKey BG L) (pp : DBESSPublicParams BG L H) : Bool :=
  let T := BG.e upk.V (pp.U ⟨lastIdx hL, lastIdx_ne_L hL⟩)
  (List.finRange L).all fun k : Fin L ↦
    if k = Fin.rev j then true
    else
      match upk.Vk k with
      | none => false
      | some v => decide (T = BG.e (pp.AExt ⟨L - 1 - k.val, by omega⟩) v)

/-- Characterization of `dbeSSIsValid` returning `true`. -/
theorem dbeSSIsValid_eq_true_iff (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (j : Fin L) (upk : DBESSUserPublicKey BG L) (pp : DBESSPublicParams BG L H) :
    dbeSSIsValid BG hL H j upk pp = true ↔
      ∀ k : Fin L, k ≠ Fin.rev j →
        ∃ v : BG.G, upk.Vk k = some v ∧
          BG.e upk.V (pp.U ⟨lastIdx hL, lastIdx_ne_L hL⟩) =
            BG.e (pp.AExt ⟨L - 1 - k.val, by omega⟩) v := by
  simp only [dbeSSIsValid, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h k hkj
    have hk := h k
    simp only [hkj, ↓reduceIte] at hk
    cases hvk : upk.Vk k with
    | none => simp [hvk] at hk
    | some v =>
      simp only [hvk, decide_eq_true_eq] at hk
      exact ⟨v, rfl, hk⟩
  · intro h k
    by_cases hkj : k = Fin.rev j
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]
      obtain ⟨v, hv, heq⟩ := h k hkj
      simp [hv, heq]

/-- `DBE_SS.Encaps(S, {(j, UPK_j)}_{j ∈ S}, PP)` (`main.tex:651-660`). -/
@[expose] noncomputable def dbeSSEncaps (BG : CompositeBilinearGroup) {L secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (S : Finset (Fin L)) (upks : (j : Fin L) → j ∈ S → DBESSUserPublicKey BG L)
    (pp : DBESSPublicParams BG L H) :
    PMF (DBESSCiphertextHeader BG × BitString secParam) :=
  BG.uniformZN.map fun t ↦
    let C₁ := BG.gpow pp.g t
    let C₂ := BG.gpow (∏ j ∈ S.attach, pp.A j.1 * (upks j.1 j.2).V) t
    let CK := H.hash pp.hashSeed (BG.gpowT pp.Omega t)
    (⟨C₁, C₂⟩, CK)

/-- Expansion of `dbeSSEncaps` as a pushforward over `BG.uniformZN`. -/
theorem dbeSSEncaps_eq_map (BG : CompositeBilinearGroup) {L secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (S : Finset (Fin L)) (upks : (j : Fin L) → j ∈ S → DBESSUserPublicKey BG L)
    (pp : DBESSPublicParams BG L H) :
    dbeSSEncaps BG H S upks pp =
      BG.uniformZN.map fun t ↦
        let C₁ := BG.gpow pp.g t
        let C₂ := BG.gpow (∏ j ∈ S.attach, pp.A j.1 * (upks j.1 j.2).V) t
        let CK := H.hash pp.hashSeed (BG.gpowT pp.Omega t)
        (⟨C₁, C₂⟩, CK) :=
  rfl

/-- `DBE_SS.Decaps(S, CH, i, USK_i, {(j, UPK_j)}_{j ∈ S}, PP)` (`main.tex:662-674`). -/
@[expose] def dbeSSDecaps (BG : CompositeBilinearGroup) {L secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (S : Finset (Fin L)) (ch : DBESSCiphertextHeader BG) (i : Fin L)
    (usk : DBESSUserSecretKey BG) (upks : (j : Fin L) → j ∈ S → DBESSUserPublicKey BG L)
    (pp : DBESSPublicParams BG L H) : Option (BitString secParam) :=
  if i ∈ S then
    let revI := Fin.rev i
    if ∀ j ∈ (S.erase i).attach,
        ((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk revI).isSome then
      let D₁ := usk.K
      let D₂ := pp.U ⟨revIdx i, revIdx_ne_L i⟩
      let D₃ := ∏ j ∈ (S.erase i).attach,
        let hjne : j.1 ≠ i := Finset.ne_of_mem_erase j.2
        let v := ((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk revI).getD 1
        pp.U ⟨decIdx i j.1, decIdx_ne_L hjne⟩ * v
      some (H.hash pp.hashSeed (BG.e ch.C₂ D₂ * (BG.e ch.C₁ (D₁ * D₃))⁻¹))
    else
      none
  else
    none

/-- The complete `DBE_SS` scheme (`sec:dbe-ss-scheme`, `main.tex:601-674`) packaged as a
`DBEScheme L`. -/
noncomputable abbrev dbeSS (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) :
    DBEScheme L where
  PP := DBESSPublicParams BG L H
  USK := DBESSUserSecretKey BG
  UPK := DBESSUserPublicKey BG L
  CH := DBESSCiphertextHeader BG
  CK := BitString secParam
  setup := dbeSSSetup BG L hL H
  genKey := dbeSSGenKey BG H
  isValid := dbeSSIsValid BG hL H
  encaps := dbeSSEncaps BG H
  decaps := dbeSSDecaps BG H

/-- `setup` field of `dbeSS`. -/
theorem dbeSS_setup (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) :
    (dbeSS BG L hL H).setup = dbeSSSetup BG L hL H :=
  rfl

/-- `genKey` field of `dbeSS`. -/
theorem dbeSS_genKey (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) :
    (dbeSS BG L hL H).genKey = dbeSSGenKey BG H :=
  rfl

/-- `encaps` field of `dbeSS`. -/
theorem dbeSS_encaps (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) :
    (dbeSS BG L hL H).encaps = dbeSSEncaps BG H :=
  rfl

/-! ### Validity and Correctness of `DBE_SS` (`main.tex:676-695`) -/

/-- Pairing identity for honest parameters:
`e(g₁^a, u^{α^b} * y) = e(g₁, u)^{a * α^b}` whenever `y ∈ G_{p₃}`. -/
private theorem pairing_g₁_u_mul_Gp₃ (BG : CompositeBilinearGroup) {u y : BG.G}
    (hy : y ∈ BG.Gp₃) (a b : ZMod BG.N) :
    BG.e (BG.gpow BG.g₁ a) (BG.gpow u b * y) = BG.gpowT (BG.e BG.g₁ u) (a * b) := by
  have hg₁a : BG.gpow BG.g₁ a ∈ BG.Gp₁ := BG.gpow_mem_Gp₁ BG.g₁_mem_Gp₁ a
  rw [map_mul, BG.pairing_orthogonal_p₁_p₃ hg₁a hy, mul_one, BG.pairing_gpow]

/-- Every honestly generated key pair passes `DBE_SS.IsValid` (`main.tex:645-649`). -/
theorem dbeSS_isValid_honest (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    {pp : DBESSPublicParams BG L H} (hpp : pp ∈ (dbeSS BG L hL H).setup.support)
    (j : Fin L) {usk : DBESSUserSecretKey BG} {upk : DBESSUserPublicKey BG L}
    (hkey : (usk, upk) ∈ ((dbeSS BG L hL H).genKey j pp).support) :
    (dbeSS BG L hL H).isValid j upk pp = true := by
  change pp ∈ (dbeSSSetup BG L hL H).support at hpp
  simp only [dbeSSSetup, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hpp
  obtain ⟨α, -, u, _, Y, hY, seed, -, rfl⟩ := hpp
  have hY₃ : ∀ m, Y m ∈ BG.Gp₃ := fun m ↦
    BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hY m)
  change (usk, upk) ∈ (dbeSSGenKey BG H j _).support at hkey
  simp only [dbeSSGenKey, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hkey
  obtain ⟨γ, -, Y', hY', hpair⟩ := hkey
  have hY'₃ : ∀ k, Y' k ∈ BG.Gp₃ := fun k ↦
    BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hY' k)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  dsimp only [dbeSS]
  rw [dbeSSIsValid_eq_true_iff]
  intro k hkj
  refine ⟨BG.gpow (BG.gpow u (α ^ ((lowerIdx k).val + 1)) * Y (lowerIdx k)) γ * Y' k, by
    simp [hkj, mkDBESSPublicParams], ?_⟩
  rw [mkDBESSPublicParams_AExt]
  simp only [mkDBESSPublicParams, lastIdx, lowerIdx]
  have hLsub : L - 1 + 1 = L := by omega
  have hLsum : L - 1 - k.val + (k.val + 1) = L := by omega
  rw [pairing_g₁_u_mul_Gp₃ BG (hY₃ _), hLsub, BG.mul_gpow, ← BG.gpow_mul, mul_assoc]
  have hGp₃ : BG.gpow (Y ⟨k.val, by omega⟩) γ * Y' k ∈ BG.Gp₃ :=
    Subgroup.mul_mem BG.Gp₃ (BG.gpow_mem_Gp₃ (hY₃ _) γ) (hY'₃ k)
  rw [pairing_g₁_u_mul_Gp₃ BG hGp₃, ← mul_assoc, ← pow_add, hLsum, mul_comm (α ^ L) γ]

/-- Core algebraic pairing identity for honest keys (`main.tex:679-695`). -/
private theorem dbeSS_session_element_honest (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (u : BG.G) {Y : Fin (2 * L) → BG.G}
    (hY : ∀ m, Y m ∈ BG.Gp₃) (seed : H.Seed)
    (γ : Fin L → ZMod BG.N) {Y' : Fin L → Fin L → BG.G} (hY' : ∀ j k, Y' j k ∈ BG.Gp₃)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) (t : ZMod BG.N) :
    let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
    let pp := mkDBESSPublicParams BG hL H α UL seed
    let C₁ := BG.gpow pp.g t
    let C₂ := BG.gpow (∏ j ∈ S.attach, pp.A j.1 * BG.gpow pp.g (γ j.1)) t
    let D₁ := BG.gpow (UL (revIdx i)) (γ i) * Y' i (Fin.rev i)
    let D₂ := UL (revIdx i)
    let D₃ := ∏ j ∈ (S.erase i).attach,
      UL (decIdx i j.1) * (BG.gpow (UL (lowerIdx (Fin.rev i))) (γ j.1) * Y' j.1 (Fin.rev i))
    BG.e C₂ D₂ * (BG.e C₁ (D₁ * D₃))⁻¹ = BG.gpowT pp.Omega t := by
  intro UL pp C₁ C₂ D₁ D₂ D₃
  have hrev_idx : (revIdx i).val + 1 = L - i.val := by simp [revIdx]; omega
  have hlow_rev : lowerIdx (Fin.rev i) = revIdx i := by
    ext; simp only [lowerIdx, revIdx, Fin.val_rev]; omega
  have hdec_idx : ∀ j : Fin L, (decIdx i j).val + 1 = L - i.val + (j.val + 1) := fun j ↦ by
    simp [decIdx]; omega
  -- Step 1: Evaluate `e(C₂, D₂)`.
  have hC₂ : C₂ = BG.gpow BG.g₁ (t * ∑ j ∈ S, (α ^ (j.val + 1) + γ j)) := by
    dsimp only [C₂, pp, mkDBESSPublicParams]
    have hprod : (∏ j ∈ S.attach, BG.gpow BG.g₁ (α ^ (j.1.val + 1)) * BG.gpow BG.g₁ (γ j.1)) =
        BG.gpow BG.g₁ (∑ j ∈ S, (α ^ (j.val + 1) + γ j)) := by
      rw [BG.gpow_sum]
      calc
        _ = ∏ j ∈ S, (BG.gpow BG.g₁ (α ^ (j.val + 1)) * BG.gpow BG.g₁ (γ j)) :=
          Finset.prod_attach S (fun j ↦ BG.gpow BG.g₁ (α ^ (j.val + 1)) * BG.gpow BG.g₁ (γ j))
        _ = ∏ j ∈ S, BG.gpow BG.g₁ (α ^ (j.val + 1) + γ j) :=
          Finset.prod_congr rfl fun j _ ↦ (BG.gpow_add BG.g₁ _ _).symm
    rw [hprod, ← BG.gpow_mul, mul_comm]
  have hLHS : BG.e C₂ D₂ =
      BG.gpowT (BG.e BG.g₁ u)
        (t * (∑ j ∈ S, (α ^ (j.val + 1) + γ j)) * α ^ (L - i.val)) := by
    rw [hC₂]
    dsimp only [D₂, UL]
    rw [hrev_idx, pairing_g₁_u_mul_Gp₃ BG (hY _)]
  -- Step 2: Evaluate `e(C₁, D₁)` and `e(C₁, D₃)`.
  have hD₁ : BG.e C₁ D₁ = BG.gpowT (BG.e BG.g₁ u) (t * (α ^ (L - i.val) * γ i)) := by
    dsimp only [C₁, D₁, UL, pp, mkDBESSPublicParams]
    rw [hrev_idx, BG.mul_gpow, ← BG.gpow_mul, mul_assoc]
    have hy3 : BG.gpow (Y (revIdx i)) (γ i) * Y' i (Fin.rev i) ∈ BG.Gp₃ :=
      Subgroup.mul_mem BG.Gp₃ (BG.gpow_mem_Gp₃ (hY _) _) (hY' _ _)
    exact pairing_g₁_u_mul_Gp₃ BG hy3 t _
  have hD₃ : BG.e C₁ D₃ =
      BG.gpowT (BG.e BG.g₁ u)
        (t * ∑ j ∈ S.erase i, (α ^ (L - i.val + (j.val + 1)) + α ^ (L - i.val) * γ j)) := by
    dsimp only [C₁, D₃, pp, mkDBESSPublicParams]
    rw [BG.pairing_prod_right]
    have hterm : ∀ j ∈ (S.erase i).attach,
        BG.e (BG.gpow BG.g₁ t)
          (UL (decIdx i j.1) *
            (BG.gpow (UL (lowerIdx (Fin.rev i))) (γ j.1) * Y' j.1 (Fin.rev i))) =
        BG.gpowT (BG.e BG.g₁ u)
          (t * (α ^ (L - i.val + (j.1.val + 1)) + α ^ (L - i.val) * γ j.1)) := by
      intro j _
      rw [hlow_rev]
      dsimp only [UL]
      rw [hdec_idx j.1, hrev_idx, BG.mul_gpow, ← BG.gpow_mul]
      have hrearr :
          BG.gpow u (α ^ (L - i.val + (j.1.val + 1))) * Y (decIdx i j.1) *
            (BG.gpow u (α ^ (L - i.val) * γ j.1) * BG.gpow (Y (revIdx i)) (γ j.1) *
              Y' j.1 (Fin.rev i)) =
          BG.gpow u (α ^ (L - i.val + (j.1.val + 1)) + α ^ (L - i.val) * γ j.1) *
            (Y (decIdx i j.1) * BG.gpow (Y (revIdx i)) (γ j.1) * Y' j.1 (Fin.rev i)) := by
        rw [BG.gpow_add]
        ac_rfl
      rw [hrearr]
      have hy3 : Y (decIdx i j.1) * BG.gpow (Y (revIdx i)) (γ j.1) * Y' j.1 (Fin.rev i) ∈
          BG.Gp₃ :=
        Subgroup.mul_mem BG.Gp₃
          (Subgroup.mul_mem BG.Gp₃ (hY _) (BG.gpow_mem_Gp₃ (hY _) _)) (hY' _ _)
      exact pairing_g₁_u_mul_Gp₃ BG hy3 t _
    rw [Finset.prod_congr rfl hterm, Finset.prod_attach (S.erase i)
      (fun j ↦ BG.gpowT (BG.e BG.g₁ u)
        (t * (α ^ (L - i.val + (j.val + 1)) + α ^ (L - i.val) * γ j)))]
    have hprodT : ∀ s : Finset (Fin L), ∀ f : Fin L → ZMod BG.N,
        ∏ j ∈ s, BG.gpowT (BG.e BG.g₁ u) (f j) = BG.gpowT (BG.e BG.g₁ u) (∑ j ∈ s, f j) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, BG.gpowT_add, ih]
    rw [hprodT, ← Finset.mul_sum]
  -- Step 3: Evaluate `Ω^t` and verify the exponent identity.
  have hOmega : BG.gpowT pp.Omega t = BG.gpowT (BG.e BG.g₁ u) (t * α ^ (L + 1)) := by
    dsimp only [pp, mkDBESSPublicParams, UL, omittedIdx]
    rw [show BG.e BG.g₁ (BG.gpow u (α ^ (L + 1)) * Y ⟨L, _⟩) =
        BG.gpowT (BG.e BG.g₁ u) (α ^ (L + 1)) from by
      simpa using pairing_g₁_u_mul_Gp₃ BG (hY _) 1 (α ^ (L + 1))]
    rw [← BG.gpowT_mul, mul_comm]
  -- Step 4: Combine via `mul_inv_eq_iff_eq_mul`.
  rw [mul_inv_eq_iff_eq_mul, hLHS, hOmega, map_mul, hD₁, hD₃, ← BG.gpowT_add, ← BG.gpowT_add]
  congr 1
  have hsplit : ∑ j ∈ S, (α ^ (j.val + 1) + γ j) =
      (α ^ (i.val + 1) + γ i) + ∑ j ∈ S.erase i, (α ^ (j.val + 1) + γ j) :=
    (Finset.add_sum_erase S (fun j ↦ α ^ (j.val + 1) + γ j) hi).symm
  have hi_add : i.val + 1 + (L - i.val) = L + 1 := by omega
  have hpow_i : α ^ (i.val + 1) * α ^ (L - i.val) = α ^ (L + 1) := by rw [← pow_add, hi_add]
  have hsum_mul :
      (∑ j ∈ S.erase i, (α ^ (j.val + 1) + γ j)) * α ^ (L - i.val) =
        ∑ j ∈ S.erase i, (α ^ (L - i.val + (j.val + 1)) + α ^ (L - i.val) * γ j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mul, ← pow_add, add_comm (j.val + 1) (L - i.val), mul_comm (γ j)]
  rw [hsplit, mul_add, add_mul, mul_assoc t (∑ j ∈ S.erase i, (α ^ (j.val + 1) + γ j)), hsum_mul]
  calc
    t * (α ^ (i.val + 1) + γ i) * α ^ (L - i.val) +
        t * ∑ j ∈ S.erase i, (α ^ (L - i.val + (j.val + 1)) + α ^ (L - i.val) * γ j)
      = t * (α ^ (i.val + 1) * α ^ (L - i.val)) + t * (α ^ (L - i.val) * γ i) +
        t * ∑ j ∈ S.erase i, (α ^ (L - i.val + (j.val + 1)) + α ^ (L - i.val) * γ j) := by ring
    _ = t * α ^ (L + 1) +
        (t * (α ^ (L - i.val) * γ i) +
          t * ∑ j ∈ S.erase i, (α ^ (L - i.val + (j.val + 1)) + α ^ (L - i.val) * γ j)) := by
      rw [hpow_i]; ring

/-- Unconditional honest-key correctness of `DBE_SS` (`main.tex:676-695`). -/
theorem dbeSS_honestCorrect (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L) {secParam : ℕ}
    (H : PairwiseIndependentHashFamily BG.GT (BitString secParam)) :
    (dbeSS BG L hL H).HonestCorrect := by
  intro pp hpp keys hkeys S i hi ch ck henc
  dsimp only [dbeSS] at hpp hkeys henc ⊢
  simp only [dbeSSSetup, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hpp
  obtain ⟨α, -, u, _, Y, hY, seed, -, rfl⟩ := hpp
  have hY₃ : ∀ m, Y m ∈ BG.Gp₃ := fun m ↦
    BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hY m)
  have hkeys' : ∀ j : Fin L, ∃ γ : ZMod BG.N, ∃ Y' : Fin L → BG.G,
      (∀ k, Y' k ∈ BG.Gp₃) ∧
      keys j = (⟨BG.gpow (BG.gpow u (α ^ ((revIdx j).val + 1)) * Y (revIdx j)) γ *
          Y' (Fin.rev j)⟩,
        ⟨BG.gpow BG.g₁ γ, fun k ↦
          if k = Fin.rev j then none
          else some (BG.gpow (BG.gpow u (α ^ ((lowerIdx k).val + 1)) * Y (lowerIdx k)) γ *
            Y' k)⟩) := by
    intro j
    have hj := hkeys j
    simp only [dbeSSGenKey, mkDBESSPublicParams, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hj
    obtain ⟨γ, -, Y', hY', hpair⟩ := hj
    refine ⟨γ, Y', fun k ↦
      BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hY' k),
      hpair.symm⟩
  choose γ Y' hY' hkeyEq using hkeys'
  simp only [dbeSSEncaps, PMF.mem_support_map_iff] at henc
  obtain ⟨t, -, hchck⟩ := henc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hchck
  have hall : ∀ j ∈ (S.erase i).attach,
      (((keys j.1).2).Vk (Fin.rev i)).isSome = true := by
    intro j _
    have hjne : j.1 ≠ i := Finset.ne_of_mem_erase j.2
    have hrevne : Fin.rev i ≠ Fin.rev j.1 := fun heq ↦ hjne (Fin.rev_injective heq).symm
    rw [hkeyEq j.1]
    simp [hrevne]
  dsimp only [dbeSSDecaps]
  rw [ite_eq_left hi, ite_eq_left hall]
  congr 2
  have hD₁ : (keys i).1.K =
      BG.gpow (BG.gpow u (α ^ ((revIdx i).val + 1)) * Y (revIdx i)) (γ i) * Y' i (Fin.rev i) := by
    rw [hkeyEq i]
  have hV : ∀ j : Fin L, (keys j).2.V = BG.gpow BG.g₁ (γ j) := fun j ↦ by rw [hkeyEq j]
  have hVk : ∀ j ∈ (S.erase i).attach,
      ((keys j.1).2.Vk (Fin.rev i)).getD 1 =
        BG.gpow (BG.gpow u (α ^ ((lowerIdx (Fin.rev i)).val + 1)) * Y (lowerIdx (Fin.rev i)))
          (γ j.1) * Y' j.1 (Fin.rev i) := by
    intro j _
    have hjne : j.1 ≠ i := Finset.ne_of_mem_erase j.2
    have hrevne : Fin.rev i ≠ Fin.rev j.1 := fun heq ↦ hjne (Fin.rev_injective heq).symm
    rw [hkeyEq j.1]
    simp [hrevne]
  have hC₂_eq :
      BG.gpow (∏ j ∈ S.attach, (mkDBESSPublicParams BG hL H α
        (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed).A j.1 * (keys j.1).2.V) t =
      BG.gpow (∏ j ∈ S.attach, (mkDBESSPublicParams BG hL H α
        (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed).A j.1 * BG.gpow BG.g₁ (γ j.1)) t := by
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hV j.1]
  have hD₃_eq :
      (∏ j ∈ (S.erase i).attach,
        (mkDBESSPublicParams BG hL H α (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed).U
          ⟨decIdx i j.1, decIdx_ne_L (Finset.ne_of_mem_erase j.2)⟩ *
          ((keys j.1).2.Vk (Fin.rev i)).getD 1) =
      ∏ j ∈ (S.erase i).attach,
        (BG.gpow u (α ^ ((decIdx i j.1).val + 1)) * Y (decIdx i j.1)) *
          (BG.gpow (BG.gpow u (α ^ ((lowerIdx (Fin.rev i)).val + 1)) * Y (lowerIdx (Fin.rev i)))
            (γ j.1) * Y' j.1 (Fin.rev i)) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hVk j hj]; rfl
  rw [hC₂_eq, hD₁, hD₃_eq]
  exact dbeSS_session_element_honest BG hL H α u hY₃ seed γ hY' S i hi t

/-- Key algebraic consequence of `IsValid`: under the non-degeneracy condition `crt₁ α ≠ 0` and
`Y_L ≠ 1`, every public key `UPK_j` passing `IsValid` satisfies `e(V_j, U_k) = e(g₁, V_{j,k})`
for all `k ≠ L + 1 - j` (even when `UPK_j` is maliciously chosen). -/
private theorem isValid_pairing_eq (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (hα : BG.crt₁ α ≠ 0) {u : BG.G} (hu : u ∈ BG.Gp₁)
    {Y : Fin (2 * L) → BG.G} (hY : ∀ m, Y m ∈ BG.Gp₃) (hYL : Y (lastIdx hL) ≠ 1) (seed : H.Seed)
    (j k : Fin L) (hkj : k ≠ Fin.rev j) (upk : DBESSUserPublicKey BG L)
    (hvalid : dbeSSIsValid BG hL H j upk
      (mkDBESSPublicParams BG hL H α (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed) = true) :
    ∃ v : BG.G, upk.Vk k = some v ∧
      BG.e upk.V (BG.gpow u (α ^ (k.val + 1)) * Y (lowerIdx k)) = BG.e BG.g₁ v := by
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  let pp := mkDBESSPublicParams BG hL H α UL seed
  rw [dbeSSIsValid_eq_true_iff] at hvalid
  obtain ⟨v, hvk, hk⟩ := hvalid k hkj
  refine ⟨v, hvk, ?_⟩
  rw [mkDBESSPublicParams_AExt] at hk
  simp only [mkDBESSPublicParams, lastIdx] at hk
  obtain ⟨⟨v₁, v₂, v₃⟩, hv_eq⟩ := BG.decomp_bijective.surjective upk.V
  obtain ⟨⟨w₁, w₂, w₃⟩, hw_eq⟩ := BG.decomp_bijective.surjective v
  obtain ⟨μ₁, hu_eq⟩ := BG.exists_pow_g₁_of_mem_Gp₁ hu
  obtain ⟨yL, hyL_eq⟩ := BG.exists_pow_g₃_of_mem_Gp₃ (hY (lastIdx hL))
  obtain ⟨yk, hyk_eq⟩ := BG.exists_pow_g₃_of_mem_Gp₃ (hY (lowerIdx k))
  dsimp only at hv_eq hw_eq
  have hyL_ne : yL ≠ 0 := by
    intro h0
    apply hYL
    rw [hyL_eq, h0, ZMod.val_zero, pow_zero]
  have hpair13 : ∀ (a₁ b₁ : ZMod BG.p₁) (a₂ : ZMod BG.p₂) (a₃ b₃ : ZMod BG.p₃),
      BG.e (BG.g₁ ^ a₁.val * BG.g₂ ^ a₂.val * BG.g₃ ^ a₃.val)
        (BG.g₁ ^ b₁.val * BG.g₃ ^ b₃.val) =
      BG.e BG.g₁ BG.g₁ ^ (a₁ * b₁).val * BG.e BG.g₂ BG.g₂ ^ (0 : ZMod BG.p₂).val *
        BG.e BG.g₃ BG.g₃ ^ (a₃ * b₃).val := by
    intro a₁ b₁ a₂ a₃ b₃
    have h1 : BG.g₁ ^ a₁.val ∈ BG.Gp₁ := Subgroup.pow_mem BG.Gp₁ BG.g₁_mem_Gp₁ _
    have h2 : BG.g₂ ^ a₂.val ∈ BG.Gp₂ := Subgroup.pow_mem BG.Gp₂ BG.g₂_mem_Gp₂ _
    have h3 : BG.g₃ ^ a₃.val ∈ BG.Gp₃ := Subgroup.pow_mem BG.Gp₃ BG.g₃_mem_Gp₃ _
    have hb1 : BG.g₁ ^ b₁.val ∈ BG.Gp₁ := Subgroup.pow_mem BG.Gp₁ BG.g₁_mem_Gp₁ _
    have hb3 : BG.g₃ ^ b₃.val ∈ BG.Gp₃ := Subgroup.pow_mem BG.Gp₃ BG.g₃_mem_Gp₃ _
    have he1 : BG.e BG.g₁ BG.g₁ ^ BG.p₁ = 1 := by
      rw [← BG.orderOf_e_g₁, pow_orderOf_eq_one]
    have he3 : BG.e BG.g₃ BG.g₃ ^ BG.p₃ = 1 := by
      rw [← BG.orderOf_e_g₃, pow_orderOf_eq_one]
    simp only [map_mul, MonoidHom.mul_apply, BG.pairing_orthogonal_p₁_p₃ h1 hb3,
      BG.pairing_orthogonal_p₂_p₁ h2 hb1, BG.pairing_orthogonal_p₂_p₃ h2 hb3,
      BG.pairing_orthogonal_p₃_p₁ h3 hb1, mul_one, one_mul, ZMod.val_zero, pow_zero]
    rw [map_pow, map_pow, MonoidHom.pow_apply, map_pow, map_pow, MonoidHom.pow_apply,
      CompositeBilinearGroup.pow_zmod_mul he1, CompositeBilinearGroup.pow_zmod_mul he3]
  have hpair1 : ∀ (a₁ b₁ : ZMod BG.p₁) (b₂ : ZMod BG.p₂) (b₃ : ZMod BG.p₃),
      BG.e (BG.g₁ ^ a₁.val) (BG.g₁ ^ b₁.val * BG.g₂ ^ b₂.val * BG.g₃ ^ b₃.val) =
      BG.e BG.g₁ BG.g₁ ^ (a₁ * b₁).val * BG.e BG.g₂ BG.g₂ ^ (0 : ZMod BG.p₂).val *
        BG.e BG.g₃ BG.g₃ ^ (0 : ZMod BG.p₃).val := by
    intro a₁ b₁ b₂ b₃
    have h1 : BG.g₁ ^ a₁.val ∈ BG.Gp₁ := Subgroup.pow_mem BG.Gp₁ BG.g₁_mem_Gp₁ _
    have hb2 : BG.g₂ ^ b₂.val ∈ BG.Gp₂ := Subgroup.pow_mem BG.Gp₂ BG.g₂_mem_Gp₂ _
    have hb3 : BG.g₃ ^ b₃.val ∈ BG.Gp₃ := Subgroup.pow_mem BG.Gp₃ BG.g₃_mem_Gp₃ _
    have he1 : BG.e BG.g₁ BG.g₁ ^ BG.p₁ = 1 := by
      rw [← BG.orderOf_e_g₁, pow_orderOf_eq_one]
    simp only [map_mul, BG.pairing_orthogonal_p₁_p₂ h1 hb2, BG.pairing_orthogonal_p₁_p₃ h1 hb3,
      mul_one, ZMod.val_zero, pow_zero]
    rw [map_pow, map_pow, MonoidHom.pow_apply, CompositeBilinearGroup.pow_zmod_mul he1]
  have hu_pow : ∀ m : ℕ, BG.gpow u (α ^ m) = BG.g₁ ^ (μ₁ * (BG.crt₁ α) ^ m).val := fun m ↦ by
    have hg1p : BG.g₁ ^ BG.p₁ = 1 := by rw [← BG.orderOf_g₁, pow_orderOf_eq_one]
    rw [BG.gpow_eq_pow_crt₁ hu, hu_eq, map_pow, ← CompositeBilinearGroup.pow_zmod_mul hg1p]
  have hLsub : L - 1 + 1 = L := by omega
  have hA_pow : BG.gpow BG.g₁ (α ^ (L - 1 - k.val)) =
      BG.g₁ ^ ((BG.crt₁ α) ^ (L - 1 - k.val)).val := by
    rw [BG.gpow_eq_pow_crt₁ BG.g₁_mem_Gp₁, map_pow]
  have hUL_eq : BG.gpow u (α ^ (L - 1 + 1)) * Y ⟨L - 1, by omega⟩ =
      BG.g₁ ^ (μ₁ * (BG.crt₁ α) ^ L).val * BG.g₃ ^ yL.val := by
    rw [hLsub, hu_pow L, show (⟨L - 1, by omega⟩ : Fin (2 * L)) = lastIdx hL from rfl, hyL_eq]
  rw [← hv_eq, ← hw_eq, hUL_eq, hA_pow, hpair13, hpair1] at hk
  have htriple :
      (v₁ * (μ₁ * BG.crt₁ α ^ L), (0 : ZMod BG.p₂), v₃ * yL) =
      (BG.crt₁ α ^ (L - 1 - k.val) * w₁, (0 : ZMod BG.p₂), (0 : ZMod BG.p₃)) :=
    BG.decompGT_bijective.injective hk
  have hEq1 : v₁ * (μ₁ * BG.crt₁ α ^ L) = BG.crt₁ α ^ (L - 1 - k.val) * w₁ :=
    (Prod.mk.inj htriple).1
  have hEq3 : v₃ * yL = 0 := (Prod.mk.inj (Prod.mk.inj htriple).2).2
  have : Fact BG.p₁.Prime := ⟨BG.prime_p₁⟩
  have : Fact BG.p₃.Prime := ⟨BG.prime_p₃⟩
  have hv3_zero : v₃ = 0 := (mul_eq_zero.mp hEq3).resolve_right hyL_ne
  have hw1_eq : w₁ = v₁ * (μ₁ * BG.crt₁ α ^ (k.val + 1)) := by
    have hpow_split : BG.crt₁ α ^ L = BG.crt₁ α ^ (L - 1 - k.val) * BG.crt₁ α ^ (k.val + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow_ne : BG.crt₁ α ^ (L - 1 - k.val) ≠ 0 := pow_ne_zero _ hα
    rw [hpow_split] at hEq1
    have hEq1' : BG.crt₁ α ^ (L - 1 - k.val) * (v₁ * (μ₁ * BG.crt₁ α ^ (k.val + 1))) =
        BG.crt₁ α ^ (L - 1 - k.val) * w₁ := by
      calc
        _ = v₁ * (μ₁ * (BG.crt₁ α ^ (L - 1 - k.val) * BG.crt₁ α ^ (k.val + 1))) := by ring
        _ = BG.crt₁ α ^ (L - 1 - k.val) * w₁ := hEq1
    exact (mul_left_cancel₀ hpow_ne hEq1').symm
  have hpair1_g₁ := hpair1 1 w₁ w₂ w₃
  rw [ZMod.val_one, pow_one, one_mul] at hpair1_g₁
  rw [← hv_eq, ← hw_eq, hu_pow (k.val + 1), hyk_eq, hpair13, hpair1_g₁, hv3_zero, zero_mul, hw1_eq]

/-- Correctness of `DBE_SS` for arbitrary (possibly malicious) `IsValid` public keys whenever
`crt₁ α ≠ 0` and `Y_L ≠ 1` (the exact sharp condition for `IsValid` to enforce the `G_{p₁}`
relation and exclude `G_{p₃}` components in `V_j`). -/
theorem dbeSS_validKeyCorrect_of_nonzero (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (α : ZMod BG.N) (hα : BG.crt₁ α ≠ 0) {u : BG.G} (hu : u ∈ BG.Gp₁)
    {Y : Fin (2 * L) → BG.G} (hY : ∀ m, Y m ∈ BG.Gp₃) (hYL : Y (lastIdx hL) ≠ 1) (seed : H.Seed)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    {usk : DBESSUserSecretKey BG} {upk : DBESSUserPublicKey BG L}
    (hkey : (usk, upk) ∈ ((dbeSS BG L hL H).genKey i
      (mkDBESSPublicParams BG hL H α
        (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed)).support)
    (upks : (j : Fin L) → j ∈ S → DBESSUserPublicKey BG L) (hupk_i : upks i hi = upk)
    (hvalid : ∀ j (hj : j ∈ S),
      dbeSSIsValid BG hL H j (upks j hj)
        (mkDBESSPublicParams BG hL H α (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed) = true)
    (ch : DBESSCiphertextHeader BG) (ck : BitString secParam)
    (henc : (ch, ck) ∈ ((dbeSS BG L hL H).encaps S upks
      (mkDBESSPublicParams BG hL H α
        (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed)).support) :
    (dbeSS BG L hL H).decaps S ch i usk upks
      (mkDBESSPublicParams BG hL H α (fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m) seed) =
      some ck := by
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  let pp := mkDBESSPublicParams BG hL H α UL seed
  change (usk, upk) ∈ (dbeSSGenKey BG H i pp).support at hkey
  simp only [dbeSSGenKey, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hkey
  obtain ⟨γᵢ, -, Y'ᵢ, hY'ᵢ, hpair⟩ := hkey
  have hY'ᵢ₃ : ∀ k, Y'ᵢ k ∈ BG.Gp₃ := fun k ↦
    BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hY'ᵢ k)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  change (ch, ck) ∈ (dbeSSEncaps BG H S upks pp).support at henc
  simp only [dbeSSEncaps, PMF.mem_support_map_iff] at henc
  obtain ⟨t, -, hchck⟩ := henc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hchck
  have hj_rel : ∀ j ∈ (S.erase i).attach,
      ∃ v : BG.G, (upks j.1 (Finset.mem_of_mem_erase j.2)).Vk (Fin.rev i) = some v ∧
        BG.e (upks j.1 (Finset.mem_of_mem_erase j.2)).V (UL (revIdx i)) = BG.e BG.g₁ v := by
    intro j _
    have hjne : j.1 ≠ i := Finset.ne_of_mem_erase j.2
    have hrevne : Fin.rev i ≠ Fin.rev j.1 := fun heq ↦ hjne (Fin.rev_injective heq).symm
    obtain ⟨v, hv, hpeq⟩ := isValid_pairing_eq BG hL H α hα hu hY hYL seed j.1 (Fin.rev i)
      hrevne (upks j.1 (Finset.mem_of_mem_erase j.2))
      (hvalid j.1 (Finset.mem_of_mem_erase j.2))
    refine ⟨v, hv, ?_⟩
    have hlow : lowerIdx (Fin.rev i) = revIdx i := by
      ext; simp only [lowerIdx, revIdx, Fin.val_rev]; omega
    have hidx : (Fin.rev i).val + 1 = (revIdx i).val + 1 := by
      simp only [revIdx, Fin.val_rev]; omega
    simpa only [UL, hlow, hidx] using hpeq
  have hall : ∀ j ∈ (S.erase i).attach,
      ((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk (Fin.rev i)).isSome = true := by
    intro j hj
    obtain ⟨v, hv, -⟩ := hj_rel j hj
    simp [hv]
  change dbeSSDecaps BG H S _ i _ upks pp = some _
  dsimp only [dbeSSDecaps]
  rw [ite_eq_left hi, ite_eq_left hall]
  congr 2
  rw [mul_inv_eq_iff_eq_mul]
  have hrev_idx : (revIdx i).val + 1 = L - i.val := by simp [revIdx]; omega
  have hdec_idx : ∀ j : Fin L, (decIdx i j).val + 1 = L - i.val + (j.val + 1) := fun j ↦ by
    simp [decIdx]; omega
  have hhi_add : i.val + 1 + (L - i.val) = L + 1 := by omega
  have hC₂ : BG.e (BG.gpow (∏ j ∈ S.attach, pp.A j.1 * (upks j.1 j.2).V) t) (UL (revIdx i)) =
      BG.gpowT (∏ j ∈ S.attach, BG.e (pp.A j.1) (UL (revIdx i)) *
        BG.e (upks j.1 j.2).V (UL (revIdx i))) t := by
    rw [BG.pairing_gpow_left, BG.pairing_prod_left]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_mul (BG.e), MonoidHom.mul_apply]
  have hsplit : (∏ j ∈ S.attach, BG.e (pp.A j.1) (UL (revIdx i)) *
        BG.e (upks j.1 j.2).V (UL (revIdx i))) =
      (BG.e (pp.A i) (UL (revIdx i)) * BG.e (upks i hi).V (UL (revIdx i))) *
        ∏ j ∈ (S.erase i).attach,
          BG.e (pp.A j.1) (UL (revIdx i)) *
            BG.e (upks j.1 (Finset.mem_of_mem_erase j.2)).V (UL (revIdx i)) := by
    let F : (j : Fin L) → j ∈ S → BG.GT := fun j hj ↦
      BG.e (pp.A j) (UL (revIdx i)) * BG.e (upks j hj).V (UL (revIdx i))
    change ∏ j ∈ S.attach, F j.1 j.2 = F i hi *
      ∏ j ∈ (S.erase i).attach, F j.1 (Finset.mem_of_mem_erase j.2)
    have himem : (⟨i, hi⟩ : {j // j ∈ S}) ∈ S.attach := Finset.mem_attach S ⟨i, hi⟩
    rw [← Finset.mul_prod_erase S.attach (fun j ↦ F j.1 j.2) himem]
    congr 1
    refine (Finset.prod_nbij (fun j ↦ ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ?_ ?_ ?_ ?_).symm
    · intro j _
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ Finset.ne_of_mem_erase j.2 (congrArg Subtype.val h), Finset.mem_attach _ _⟩
    · intro a _ b _ h
      dsimp only at h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_erase] at ha
      have hne : a.1 ≠ i := fun h ↦ ha.1 (Subtype.ext h)
      refine ⟨⟨a.1, Finset.mem_erase.mpr ⟨hne, a.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro _ _; rfl
  have hAi : BG.e (pp.A i) (UL (revIdx i)) = pp.Omega := by
    dsimp only [pp, mkDBESSPublicParams, UL, omittedIdx]
    rw [hrev_idx, pairing_g₁_u_mul_Gp₃ BG (hY _), ← pow_add, hhi_add]
    simpa using (pairing_g₁_u_mul_Gp₃ BG (hY _) 1 (α ^ (L + 1))).symm
  have hVi : BG.e (upks i hi).V (UL (revIdx i)) =
      BG.e BG.g₁ (BG.gpow (UL (revIdx i)) γᵢ * Y'ᵢ (Fin.rev i)) := by
    rw [hupk_i]
    dsimp only [pp, mkDBESSPublicParams, UL]
    rw [hrev_idx, pairing_g₁_u_mul_Gp₃ BG (hY _), BG.mul_gpow, ← BG.gpow_mul, mul_assoc]
    have hy3 : BG.gpow (Y (revIdx i)) γᵢ * Y'ᵢ (Fin.rev i) ∈ BG.Gp₃ :=
      Subgroup.mul_mem BG.Gp₃ (BG.gpow_mem_Gp₃ (hY _) _) (hY'ᵢ₃ _)
    conv_rhs =>
      rw [show BG.g₁ = BG.gpow BG.g₁ 1 from (BG.gpow_one BG.g₁).symm,
        pairing_g₁_u_mul_Gp₃ BG hy3, one_mul]
    rw [mul_comm γᵢ]
  have hAj : ∀ j ∈ (S.erase i).attach,
      BG.e (pp.A j.1) (UL (revIdx i)) = BG.e BG.g₁ (UL (decIdx i j.1)) := by
    intro j _
    dsimp only [pp, mkDBESSPublicParams, UL]
    rw [hrev_idx, hdec_idx j.1, pairing_g₁_u_mul_Gp₃ BG (hY _), ← pow_add,
      add_comm (j.1.val + 1) (L - i.val)]
    simpa using (pairing_g₁_u_mul_Gp₃ BG (hY _) 1 (α ^ (L - i.val + (j.1.val + 1)))).symm
  have hVj : ∀ j ∈ (S.erase i).attach,
      BG.e (upks j.1 (Finset.mem_of_mem_erase j.2)).V (UL (revIdx i)) =
        BG.e BG.g₁ (((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk (Fin.rev i)).getD 1) := by
    intro j hj
    obtain ⟨v, hv, hpeq⟩ := hj_rel j hj
    rw [hv, Option.getD_some, hpeq]
  have hD₃_pair :
      (∏ j ∈ (S.erase i).attach,
        BG.e (pp.A j.1) (UL (revIdx i)) *
          BG.e (upks j.1 (Finset.mem_of_mem_erase j.2)).V (UL (revIdx i))) =
      BG.e BG.g₁ (∏ j ∈ (S.erase i).attach,
        UL (decIdx i j.1) *
          ((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk (Fin.rev i)).getD 1) := by
    rw [BG.pairing_prod_right]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hAj j hj, hVj j hj, ← map_mul]
  change BG.e (BG.gpow (∏ j ∈ S.attach, pp.A j.1 * (upks j.1 j.2).V) t) (UL (revIdx i)) =
    BG.gpowT pp.Omega t *
      BG.e (BG.gpow pp.g t) ((BG.gpow (UL (revIdx i)) γᵢ * Y'ᵢ (Fin.rev i)) *
        ∏ j ∈ (S.erase i).attach,
          UL (decIdx i j.1) * ((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk (Fin.rev i)).getD 1)
  rw [hC₂, hsplit, hAi, hVi, hD₃_pair, mul_assoc, BG.mul_gpowT, ← map_mul,
    show pp.g = BG.g₁ from rfl, BG.pairing_gpow_left]

/-- Counterexample supporting `## Formalization Notes`: when `α = 0` (which lies in the support of
`DBE_SS.Setup` as specified in `main.tex:618`), there exists a public key `UPK_0` passing
`DBE_SS.IsValid` for which `DBE_SS.Decaps` outputs a value different from `CK`. This demonstrates
that `crt₁ α ≠ 0` (as well as `Y_L ≠ 1`) is necessary for `ValidKeyCorrect` against arbitrary
`IsValid` keys. -/
theorem dbeSS_validKeyCorrect_counterexample :
    let BG := zmodBilinearGroup 2 3 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    ∃ (H : PairwiseIndependentHashFamily BG.GT (BitString 1))
      (pp : DBESSPublicParams BG 2 H)
      (usk₁ : DBESSUserSecretKey BG) (upk₁ : DBESSUserPublicKey BG 2)
      (upks : (j : Fin 2) → j ∈ (Finset.univ : Finset (Fin 2)) → DBESSUserPublicKey BG 2)
      (ch : DBESSCiphertextHeader BG) (ck : BitString 1),
      pp ∈ (dbeSS BG 2 (by decide) H).setup.support ∧
      (usk₁, upk₁) ∈ ((dbeSS BG 2 (by decide) H).genKey ⟨1, by decide⟩ pp).support ∧
      upks ⟨1, by decide⟩ (Finset.mem_univ _) = upk₁ ∧
      (∀ j (hj : j ∈ (Finset.univ : Finset (Fin 2))),
        (dbeSS BG 2 (by decide) H).isValid j (upks j hj) pp = true) ∧
      (ch, ck) ∈ ((dbeSS BG 2 (by decide) H).encaps Finset.univ upks pp).support ∧
      (dbeSS BG 2 (by decide) H).decaps Finset.univ ch ⟨1, by decide⟩ usk₁ upks pp ≠ some ck := by
  intro BG
  let H := affineHashFamily BG.GT 1
  have hene : (BG.e BG.g₁ BG.g₁)⁻¹ ≠ (1 : BG.GT) := by
    intro h
    have h1 : BG.e BG.g₁ BG.g₁ = 1 := inv_eq_one.mp h
    have hord : orderOf (BG.e BG.g₁ BG.g₁) = 1 := by rw [h1, orderOf_one]
    have h2 := BG.orderOf_e_g₁
    change orderOf (BG.e BG.g₁ BG.g₁) = 2 at h2
    omega
  have hex_seed : ∃ s : H.Seed, H.hash s (BG.e BG.g₁ BG.g₁)⁻¹ ≠ H.hash s 1 := by
    by_contra h
    push Not at h
    have hdens := H.pairwiseIndependent.dens_filter_apply_eq_and_apply_eq hene
      (fun _ ↦ false) (fun _ ↦ true)
    have hempty : (Finset.univ.filter fun s : H.Seed ↦
        H.hash s (BG.e BG.g₁ BG.g₁)⁻¹ = (fun _ ↦ false) ∧ H.hash s 1 = (fun _ ↦ true)) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      rw [h s, h2] at h1
      have h0 := congrFun h1 0
      simp at h0
    rw [hempty, Finset.dens_empty] at hdens
    have hne : ((Fintype.card (BitString 1) : ℚ≥0) ^ 2)⁻¹ ≠ 0 := by simp
    exact hne hdens.symm
  obtain ⟨seed, hseed⟩ := hex_seed
  let UL : Fin (2 * 2) → BG.G := fun _ ↦ 1
  let pp := mkDBESSPublicParams BG (by decide : 0 < 2) H 0 UL seed
  have hpp_supp : pp ∈ (dbeSS BG 2 (by decide) H).setup.support := by
    change pp ∈ (dbeSSSetup BG 2 (by decide) H).support
    simp only [dbeSSSetup, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨0, BG.mem_support_uniformZN 0, 1, BG.one_mem_support_uniformGp₁, fun _ ↦ 1, ?_, seed,
      PMF.mem_support_uniformOfFintype _, ?_⟩
    · rw [mem_support_sampleFin_iff]
      intro _
      exact BG.one_mem_support_uniformGp₃
    · have hUL : (fun m : Fin (2 * 2) ↦ BG.gpow (1 : BG.G) ((0 : ZMod BG.N) ^ (m.val + 1)) * 1) =
          UL := by funext m; simp [UL]
      simp only [hUL, pp]
  let usk₁ : DBESSUserSecretKey BG := ⟨1⟩
  let upk₁ : DBESSUserPublicKey BG 2 :=
    ⟨1, fun k ↦ if k = Fin.rev ⟨1, by decide⟩ then none else some 1⟩
  have hkey₁ : (usk₁, upk₁) ∈ ((dbeSS BG 2 (by decide) H).genKey ⟨1, by decide⟩ pp).support := by
    change (usk₁, upk₁) ∈ (dbeSSGenKey BG H ⟨1, by decide⟩ pp).support
    simp only [dbeSSGenKey, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨0, BG.mem_support_uniformZN 0, fun _ ↦ 1, ?_, ?_⟩
    · rw [mem_support_sampleFin_iff]
      intro _
      exact BG.one_mem_support_uniformGp₃
    · ext <;> simp [usk₁, upk₁]
  let upk₀ : DBESSUserPublicKey BG 2 :=
    ⟨1, fun k ↦ if k = Fin.rev ⟨0, by decide⟩ then none else some BG.g₁⟩
  let upks : (j : Fin 2) → j ∈ (Finset.univ : Finset (Fin 2)) → DBESSUserPublicKey BG 2 :=
    fun j _ ↦ if j.val = 0 then upk₀ else upk₁
  have hvalid : ∀ j (hj : j ∈ (Finset.univ : Finset (Fin 2))),
      (dbeSS BG 2 (by decide) H).isValid j (upks j hj) pp = true := by
    intro j _
    fin_cases j
    · change dbeSSIsValid BG (by decide) H ⟨0, by decide⟩ upk₀ pp = true
      rw [dbeSSIsValid_eq_true_iff]
      intro k hk0
      fin_cases k
      · refine ⟨BG.g₁, by simp [upk₀], ?_⟩
        have hA1 : (mkDBESSPublicParams BG (by decide : 0 < 2) H 0 (fun _ ↦ 1) seed).AExt
            ⟨1, by decide⟩ = 1 := by
          rw [mkDBESSPublicParams_AExt]; simp
        change BG.e (1 : BG.G) (1 : BG.G) = BG.e ((mkDBESSPublicParams BG (by decide : 0 < 2) H 0
          (fun _ ↦ 1) seed).AExt ⟨1, by decide⟩) BG.g₁
        rw [hA1]
        simp
      · exact absurd (by decide : (⟨1, by decide⟩ : Fin 2) = Fin.rev ⟨0, by decide⟩) hk0
    · exact dbeSS_isValid_honest BG 2 (by decide) H hpp_supp ⟨1, by decide⟩ hkey₁
  let ch : DBESSCiphertextHeader BG := ⟨BG.g₁, 1⟩
  let ck : BitString 1 := H.hash seed 1
  have henc : (ch, ck) ∈ ((dbeSS BG 2 (by decide) H).encaps Finset.univ upks pp).support := by
    change (ch, ck) ∈ (dbeSSEncaps BG H Finset.univ upks pp).support
    simp only [dbeSSEncaps, PMF.mem_support_map_iff]
    refine ⟨1, BG.mem_support_uniformZN 1, ?_⟩
    have hprod : (∏ j ∈ (Finset.univ : Finset (Fin 2)).attach,
        pp.A j.1 * (upks j.1 j.2).V) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hAj : pp.A j.1 = 1 := by simp [pp, mkDBESSPublicParams]
      have hVj : (upks j.1 j.2).V = 1 := by
        dsimp only [upks]; split_ifs <;> rfl
      rw [hAj, hVj, one_mul]
    have hOm : pp.Omega = 1 := by simp [pp, mkDBESSPublicParams, UL]
    rw [hprod, hOm]
    simp only [BG.gpow_one, BG.gpowT_one, pp, mkDBESSPublicParams, ch, ck]
  refine ⟨H, pp, usk₁, upk₁, upks, ch, ck, hpp_supp, hkey₁, rfl, hvalid, henc, ?_⟩
  have hdec : (dbeSS BG 2 (by decide) H).decaps Finset.univ ch ⟨1, by decide⟩ usk₁ upks pp =
      some (H.hash seed (BG.e BG.g₁ BG.g₁)⁻¹) := by
    let E : Finset (Fin 2) := (Finset.univ : Finset (Fin 2)).erase ⟨1, by decide⟩
    have herase : E = {⟨0, by decide⟩} := by decide
    have hall : ∀ j ∈ E.attach,
        ((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk (Fin.rev ⟨1, by decide⟩)).isSome = true := by
      intro j _
      have hj0 : j.1 = ⟨0, by decide⟩ :=
        Finset.mem_singleton.mp (herase ▸ j.2)
      simp [upks, hj0, upk₀]
    change dbeSSDecaps BG H Finset.univ ch ⟨1, by decide⟩ usk₁ upks pp = _
    dsimp only [dbeSSDecaps]
    rw [ite_eq_left (Finset.mem_univ _), ite_eq_left hall]
    congr 2
    have hD₃ : (∏ j ∈ E.attach,
        pp.U ⟨decIdx ⟨1, by decide⟩ j.1, decIdx_ne_L (Finset.ne_of_mem_erase j.2)⟩ *
          ((upks j.1 (Finset.mem_of_mem_erase j.2)).Vk (Fin.rev ⟨1, by decide⟩)).getD 1) =
        BG.g₁ := by
      have hsingle : E.attach = {⟨⟨0, by decide⟩, by decide⟩} := by
        ext x
        simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
        apply Subtype.ext
        exact Finset.mem_singleton.mp (herase ▸ x.2)
      rw [hsingle, Finset.prod_singleton]
      simp [pp, mkDBESSPublicParams, UL, upks, upk₀]
    rw [hD₃]
    simp [ch, usk₁, pp, mkDBESSPublicParams, UL]
  rw [hdec]
  intro heq
  exact hseed (Option.some.inj heq)

/-! ### Section 4.2: Adaptive Construction (`DBE_AD` via Gentry–Waters Transform) -/

/-- Slot bijection `Fin L × Bool ≃ Fin (2 * L)` mapping `(i, false) ↦ 2i + 1` (1-based `2i`) and
`(i, true) ↦ 2i` (1-based `2i - 1`), corresponding to `2i - u` for `u ∈ {0, 1}` in
`main.tex:711-759`. -/
@[expose] def gwSlot (L : ℕ) : Fin L × Bool ≃ Fin (2 * L) where
  toFun p := ⟨2 * p.1.val + if p.2 then 0 else 1, by split_ifs <;> omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, decide (k.val % 2 = 0))
  left_inv := fun ⟨i, b⟩ ↦ by
    cases b
    · apply Prod.ext
      · ext; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
    · apply Prod.ext
      · ext; dsimp only; simp only [↓reduceIte]; omega
      · dsimp only; simp only [↓reduceIte, decide_eq_true_eq]; omega
  right_inv k := by
    ext
    dsimp only
    by_cases h : k.val % 2 = 0
    · simp only [h, decide_true, ↓reduceIte]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- User secret key `USK_i = (USK_{SS, 2i - u}, u)` of `DBE_AD` (`main.tex:715-716`). -/
structure DBEADUserSecretKey (USK_SS : Type) where
  /-- The single retained `DBE_SS` secret key at slot `2i - u`. -/
  usk : USK_SS
  /-- Random bit `u ∈ {0, 1}` choosing which slot is kept. -/
  bit : Bool

/-- User public key `UPK_i = (UPK_{SS, 2i}, UPK_{SS, 2i - 1})` of `DBE_AD` (`main.tex:716`). -/
structure DBEADUserPublicKey (UPK_SS : Type) where
  /-- Public key for slot `false` (1-based `2i`). -/
  upk0 : UPK_SS
  /-- Public key for slot `true` (1-based `2i - 1`). -/
  upk1 : UPK_SS

/-- Select the `DBE_SS` public key component for bit `b` (`false ↦ upk0`, `true ↦ upk1`). -/
@[expose] def DBEADUserPublicKey.getSlot {UPK_SS : Type} (upk : DBEADUserPublicKey UPK_SS)
    (b : Bool) : UPK_SS :=
  if b then upk.upk1 else upk.upk0

/-- Slot `false` of a `DBEADUserPublicKey` is `upk0`. -/
theorem DBEADUserPublicKey.getSlot_false {UPK_SS : Type} (upk : DBEADUserPublicKey UPK_SS) :
    upk.getSlot false = upk.upk0 :=
  rfl

/-- Slot `true` of a `DBEADUserPublicKey` is `upk1`. -/
theorem DBEADUserPublicKey.getSlot_true {UPK_SS : Type} (upk : DBEADUserPublicKey UPK_SS) :
    upk.getSlot true = upk.upk1 :=
  rfl

/-- Ciphertext header `CH = (CH_{SS, 0}, CH_{SS, 1}, CT_0, CT_1, z)` of `DBE_AD`
(`main.tex:739-740`). -/
structure DBEADHeader (CH_SS CT : Type) (L : ℕ) where
  /-- First `DBE_SS` ciphertext header for subset `S_0`. -/
  ch0 : CH_SS
  /-- Second `DBE_SS` ciphertext header for subset `S_1`. -/
  ch1 : CH_SS
  /-- First SKE ciphertext encrypting session key `CK` under `CK_{SS, 0}`. -/
  ct0 : CT
  /-- Second SKE ciphertext encrypting session key `CK` under `CK_{SS, 1}`. -/
  ct1 : CT
  /-- Partitioning bits `z : Fin L → Bool` (`S_0 = {2j - z_j}`, `S_1 = {2j - (1 - z_j)}`). -/
  z : Fin L → Bool

/-- Derive the two `2L`-user subsets `S_0 = {2j - z_j}` and `S_1 = {2j - (1 - z_j)}` from
`S ⊆ [L]` and `z : Fin L → Bool` (`main.tex:727-728, 747-748`). -/
@[expose] def gwSubset {L : ℕ} (S : Finset (Fin L)) (z : Fin L → Bool) (branch : Bool) :
    Finset (Fin (2 * L)) :=
  S.image fun j ↦ gwSlot L (j, if branch then !(z j) else z j)

/-- Membership characterization for `gwSubset`. -/
theorem mem_gwSubset_iff {L : ℕ} {S : Finset (Fin L)} {z : Fin L → Bool} {branch : Bool}
    {k : Fin (2 * L)} :
    k ∈ gwSubset S z branch ↔ ∃ j ∈ S, gwSlot L (j, if branch then !(z j) else z j) = k :=
  Finset.mem_image

/-- Extract the underlying `DBE_SS` public key on `gwSubset S z branch` from `DBE_AD` public keys
on `S`. -/
@[expose] def gwProjectUPKs {L : ℕ} {UPK_SS : Type} (S : Finset (Fin L)) (z : Fin L → Bool)
    (branch : Bool) (upks : (j : Fin L) → j ∈ S → DBEADUserPublicKey UPK_SS)
    (k : Fin (2 * L)) (hk : k ∈ gwSubset S z branch) : UPK_SS :=
  let p := (gwSlot L).symm k
  have hj : p.1 ∈ S := by
    rw [gwSubset, Finset.mem_image] at hk
    obtain ⟨j, hjS, hjk⟩ := hk
    have hEq := (gwSlot L).symm_apply_eq.mpr hjk.symm
    have hjEq : p.1 = j := congrArg Prod.fst hEq
    rwa [hjEq]
  (upks p.1 hj).getSlot p.2

/-- Evaluation of `gwProjectUPKs` on a global public-key table `Fin L → DBEADUserPublicKey`. -/
theorem gwProjectUPKs_apply_total {L : ℕ} {UPK_SS : Type} (S : Finset (Fin L)) (z : Fin L → Bool)
    (branch : Bool) (upks : Fin L → DBEADUserPublicKey UPK_SS)
    (k : Fin (2 * L)) (hk : k ∈ gwSubset S z branch) :
    gwProjectUPKs S z branch (fun j _ ↦ upks j) k hk =
      (upks ((gwSlot L).symm k).1).getSlot ((gwSlot L).symm k).2 :=
  rfl

/-- Membership of `gwSlot L (i, u)` in `gwSubset S z branch`. -/
theorem gwSlot_mem_gwSubset {L : ℕ} {S : Finset (Fin L)} {z : Fin L → Bool} {i : Fin L}
    (hi : i ∈ S) (u : Bool) :
    gwSlot L (i, u) ∈ gwSubset S z (u != z i) := by
  rw [gwSubset, Finset.mem_image]
  refine ⟨i, hi, ?_⟩
  congr 1
  cases u <;> cases z i <;> rfl

/-- Generic Gentry–Waters transformation (`sec:dbe-ad-scheme`, `main.tex:697-759`) converting any
`2L`-user DBE scheme `D` and symmetric key encryption scheme `S` (with key and message space
`D.CK`) into an `L`-user DBE scheme. -/
noncomputable abbrev gwTransform {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) : DBEScheme L where
  PP := D.PP
  USK := DBEADUserSecretKey D.USK
  UPK := DBEADUserPublicKey D.UPK
  CH := DBEADHeader D.CH CT L
  CK := D.CK
  setup := D.setup
  genKey i pp :=
    (D.genKey (gwSlot L (i, false)) pp).bind fun ⟨usk0, upk0⟩ ↦
    (D.genKey (gwSlot L (i, true)) pp).bind fun ⟨usk1, upk1⟩ ↦
    (PMF.uniformOfFintype Bool).map fun u ↦
      (⟨if u then usk1 else usk0, u⟩, ⟨upk0, upk1⟩)
  isValid j upk pp :=
    D.isValid (gwSlot L (j, false)) upk.upk0 pp && D.isValid (gwSlot L (j, true)) upk.upk1 pp
  encaps Sset upks pp :=
    (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
    let S0 := gwSubset Sset z false
    let S1 := gwSubset Sset z true
    (D.encaps S0 (gwProjectUPKs Sset z false upks) pp).bind fun ⟨ch0, ck0⟩ ↦
    (D.encaps S1 (gwProjectUPKs Sset z true upks) pp).bind fun ⟨ch1, ck1⟩ ↦
    (PMF.uniformOfFintype D.CK).bind fun ck ↦
    (S.encrypt ck0 ck).bind fun ct0 ↦
    (S.encrypt ck1 ck).map fun ct1 ↦
      (⟨ch0, ch1, ct0, ct1, z⟩, ck)
  decaps Sset ch i usk upks pp :=
    if i ∈ Sset then
      let branch := usk.bit != ch.z i
      let S' := gwSubset Sset ch.z branch
      let ch' := if branch then ch.ch1 else ch.ch0
      let ct' := if branch then ch.ct1 else ch.ct0
      match D.decaps S' ch' (gwSlot L (i, usk.bit)) usk.usk
          (gwProjectUPKs Sset ch.z branch upks) pp with
      | none => none
      | some ckSS => S.decrypt ckSS ct'
    else
      none

/-- Our paper's enhanced `DBE_AD` scheme (`sec:dbe-ad-scheme`, `main.tex:697-759`), obtained by
applying the Gentry–Waters transform to `dbeSS BG (2 * L)`. -/
noncomputable abbrev dbeAD (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    {CT : Type} (S : SKEScheme (BitString secParam) (BitString secParam) CT) : DBEScheme L :=
  gwTransform (dbeSS BG (2 * L) (by omega) H) S

/-- `genKey` algorithm of `gwTransform`. -/
theorem gwTransform_genKey {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (i : Fin L) (pp : D.PP) :
    (gwTransform D S).genKey i pp =
      (D.genKey (gwSlot L (i, false)) pp).bind fun ⟨usk0, upk0⟩ ↦
      (D.genKey (gwSlot L (i, true)) pp).bind fun ⟨usk1, upk1⟩ ↦
      (PMF.uniformOfFintype Bool).map fun u ↦
        (⟨if u then usk1 else usk0, u⟩, ⟨upk0, upk1⟩) :=
  rfl

/-- `encaps` algorithm of `gwTransform`. -/
theorem gwTransform_encaps {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (Sset : Finset (Fin L))
    (upks : (j : Fin L) → j ∈ Sset → DBEADUserPublicKey D.UPK) (pp : D.PP) :
    (gwTransform D S).encaps Sset upks pp =
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
      (D.encaps (gwSubset Sset z false) (gwProjectUPKs Sset z false upks) pp).bind
        fun ⟨ch0, ck0⟩ ↦
      (D.encaps (gwSubset Sset z true) (gwProjectUPKs Sset z true upks) pp).bind
        fun ⟨ch1, ck1⟩ ↦
      (PMF.uniformOfFintype D.CK).bind fun ck ↦
      (S.encrypt ck0 ck).bind fun ct0 ↦
      (S.encrypt ck1 ck).map fun ct1 ↦
        (⟨ch0, ch1, ct0, ct1, z⟩, ck) :=
  rfl

/-- Correctness of `gwTransform` for honest keys (`main.tex:761-762`), provided every session key
of `D` lies in `S.genKey.support` (which holds automatically when `S.genKey` is uniform on `D.CK`).
-/
theorem gwTransform_honestCorrect {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (hD : D.HonestCorrect) (hS : S.Correct)
    (hKeySupp : ∀ ck : D.CK, ck ∈ S.genKey.support) :
    (gwTransform D S).HonestCorrect := by
  intro pp hpp keys hkeys Sset i hi ch ck henc
  dsimp only [gwTransform] at hpp hkeys henc ⊢
  have hunpack : ∀ j : Fin L,
      ∃ (usk0 usk1 : D.USK) (upk0 upk1 : D.UPK) (u : Bool),
        (usk0, upk0) ∈ (D.genKey (gwSlot L (j, false)) pp).support ∧
        (usk1, upk1) ∈ (D.genKey (gwSlot L (j, true)) pp).support ∧
        keys j = (⟨if u then usk1 else usk0, u⟩, ⟨upk0, upk1⟩) := by
    intro j
    have hj := hkeys j
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hj
    obtain ⟨⟨usk0, upk0⟩, h0, ⟨usk1, upk1⟩, h1, u, -, heq⟩ := hj
    exact ⟨usk0, usk1, upk0, upk1, u, h0, h1, heq.symm⟩
  choose usk0 usk1 upk0 upk1 u h0 h1 hkeyEq using hunpack
  let keysSS : Fin (2 * L) → D.USK × D.UPK := fun k ↦
    let p := (gwSlot L).symm k
    if p.2 then (usk1 p.1, upk1 p.1) else (usk0 p.1, upk0 p.1)
  have hkeysSS : ∀ k : Fin (2 * L), keysSS k ∈ (D.genKey k pp).support := by
    intro k
    dsimp only [keysSS]
    set p := (gwSlot L).symm k with hp
    have hkp : k = gwSlot L p := (gwSlot L).symm_apply_eq.mp hp.symm
    cases hb : p.2 with
    | false =>
      have hk' : k = gwSlot L (p.1, false) := by rw [hkp, ← hb]
      rw [hk']; exact h0 p.1
    | true =>
      have hk' : k = gwSlot L (p.1, true) := by rw [hkp, ← hb]
      rw [hk']; exact h1 p.1
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at henc
  obtain ⟨z, -, ⟨ch0, ck0⟩, hch0, ⟨ch1, ck1⟩, hch1, ck', -, ct0, hct0, ct1, hct1, hpair⟩ := henc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hproj : ∀ (branch : Bool) (k : Fin (2 * L)) (hk : k ∈ gwSubset Sset z branch),
      gwProjectUPKs Sset z branch (fun j _ ↦ (keys j).2) k hk = (keysSS k).2 := by
    intro branch k hk
    simp only [gwProjectUPKs, keysSS, DBEADUserPublicKey.getSlot]
    rw [hkeyEq ((gwSlot L).symm k).1]
    cases ((gwSlot L).symm k).2 <;> rfl
  simp only [hi, ↓reduceIte]
  set branch := (keys i).1.bit != z i
  have hprojEq : gwProjectUPKs Sset z branch (fun j _ ↦ (keys j).2) =
      fun k _ ↦ (keysSS k).2 := funext fun k ↦ funext fun hk ↦ hproj branch k hk
  have hmem : gwSlot L (i, (keys i).1.bit) ∈ gwSubset Sset z branch :=
    gwSlot_mem_gwSubset hi (keys i).1.bit
  have husk_eq : (keys i).1.usk = (keysSS (gwSlot L (i, (keys i).1.bit))).1 := by
    rw [hkeyEq i]
    simp only [keysSS, Equiv.symm_apply_apply]
    cases u i <;> rfl
  rw [hprojEq, husk_eq]
  cases hbr : branch with
  | false =>
    have hch0' :
        (ch0, ck0) ∈ (D.encaps (gwSubset Sset z false) (fun k _ ↦ (keysSS k).2) pp).support := by
      have hp0 : gwProjectUPKs Sset z false (fun j _ ↦ (keys j).2) = fun k _ ↦ (keysSS k).2 :=
        funext fun k ↦ funext fun hk ↦ hproj false k hk
      rwa [← hp0]
    have hdecSS := hD pp hpp keysSS hkeysSS (gwSubset Sset z false)
      (gwSlot L (i, (keys i).1.bit)) (by rwa [← hbr]) ch0 ck0 hch0'
    simp only [Bool.false_eq_true, ↓reduceIte, hdecSS]
    exact hS ck0 (hKeySupp ck0) ck' ct0 hct0
  | true =>
    have hch1' :
        (ch1, ck1) ∈ (D.encaps (gwSubset Sset z true) (fun k _ ↦ (keysSS k).2) pp).support := by
      have hp1 : gwProjectUPKs Sset z true (fun j _ ↦ (keys j).2) = fun k _ ↦ (keysSS k).2 :=
        funext fun k ↦ funext fun hk ↦ hproj true k hk
      rwa [← hp1]
    have hdecSS := hD pp hpp keysSS hkeysSS (gwSubset Sset z true)
      (gwSlot L (i, (keys i).1.bit)) (by rwa [← hbr]) ch1 ck1 hch1'
    simp only [↓reduceIte, hdecSS]
    exact hS ck1 (hKeySupp ck1) ck' ct1 hct1

/-- Correctness of `gwTransform` for arbitrary `IsValid` keys (`main.tex:761-762`). -/
theorem gwTransform_validKeyCorrect {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (hD : D.ValidKeyCorrect) (hS : S.Correct)
    (hKeySupp : ∀ ck : D.CK, ck ∈ S.genKey.support) :
    (gwTransform D S).ValidKeyCorrect := by
  intro pp hpp Sset i hi usk upk hkey upks hupki hvalid ch ck henc
  dsimp only [gwTransform] at hpp hkey hvalid henc ⊢
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hkey
  obtain ⟨⟨usk0, upk0⟩, h0, ⟨usk1, upk1⟩, h1, u, -, hpairK⟩ := hkey
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpairK
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at henc
  obtain ⟨z, -, ⟨ch0, ck0⟩, hch0, ⟨ch1, ck1⟩, hch1, ck', -, ct0, hct0, ct1, hct1, hpairE⟩ := henc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpairE
  have hvalidSS : ∀ (branch : Bool) (k : Fin (2 * L)) (hk : k ∈ gwSubset Sset z branch),
      D.isValid k (gwProjectUPKs Sset z branch upks k hk) pp = true := by
    intro branch k hk
    simp only [gwProjectUPKs, DBEADUserPublicKey.getSlot]
    set p := (gwSlot L).symm k with hp
    have hkp : k = gwSlot L p := (gwSlot L).symm_apply_eq.mp hp.symm
    have hjS : p.1 ∈ Sset := by
      rw [gwSubset, Finset.mem_image] at hk
      obtain ⟨j, hj, hjk⟩ := hk
      have hEq := (gwSlot L).symm_apply_eq.mpr hjk.symm
      rw [← hp] at hEq
      rwa [congrArg Prod.fst hEq]
    have hvj := hvalid p.1 hjS
    simp only [Bool.and_eq_true] at hvj
    cases hb : p.2 with
    | false =>
      have hk' : k = gwSlot L (p.1, false) := by rw [hkp, ← hb]
      simpa only [hk', Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte] using hvj.1
    | true =>
      have hk' : k = gwSlot L (p.1, true) := by rw [hkp, ← hb]
      simpa only [hk', Equiv.symm_apply_apply, ↓reduceIte] using hvj.2
  simp only [hi, ↓reduceIte]
  set branch := u != z i
  have hmem : gwSlot L (i, u) ∈ gwSubset Sset z branch := gwSlot_mem_gwSubset hi u
  have hupki_slot :
      gwProjectUPKs Sset z branch upks (gwSlot L (i, u)) hmem = if u then upk1 else upk0 := by
    simp only [gwProjectUPKs, Equiv.symm_apply_apply, hupki, DBEADUserPublicKey.getSlot]
  have hkey_slot :
      (if u then usk1 else usk0, if u then upk1 else upk0) ∈
        (D.genKey (gwSlot L (i, u)) pp).support := by
    cases u <;> assumption
  cases hbr : branch with
  | false =>
    have hdecSS := hD pp hpp (gwSubset Sset z false) (gwSlot L (i, u)) (by rwa [← hbr])
      (if u then usk1 else usk0) (if u then upk1 else upk0) hkey_slot
      (gwProjectUPKs Sset z false upks) (by simpa [hbr] using hupki_slot)
      (hvalidSS false) ch0 ck0 hch0
    simp only [Bool.false_eq_true, ↓reduceIte, hdecSS]
    exact hS ck0 (hKeySupp ck0) ck' ct0 hct0
  | true =>
    have hdecSS := hD pp hpp (gwSubset Sset z true) (gwSlot L (i, u)) (by rwa [← hbr])
      (if u then usk1 else usk0) (if u then upk1 else upk0) hkey_slot
      (gwProjectUPKs Sset z true upks) (by simpa [hbr] using hupki_slot)
      (hvalidSS true) ch1 ck1 hch1
    simp only [↓reduceIte, hdecSS]
    exact hS ck1 (hKeySupp ck1) ck' ct1 hct1

end Papers.arxiv_2505_17527
