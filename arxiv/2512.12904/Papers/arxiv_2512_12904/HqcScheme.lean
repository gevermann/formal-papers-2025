module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dong, Hui Feng, Qian Wang, "OptHQC:
   Optimize HQC for High-Performance Post-Quantum Cryptography", arXiv:2512.12904,
   https://arxiv.org/abs/2512.12904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.InformationTheory.Coding.Reindex
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Papers.arxiv_2512_12904.Defs
public import Papers.arxiv_2512_12904.PolyMul
public import Papers.arxiv_2512_12904.Keccak
public import Papers.arxiv_2512_12904.ReedSolomon

/-!
# HQC Cryptosystem, Concatenated RS–RM Code, OptHQC Equivalence, and Algorithm 2 Analysis

Formalization of Section 2.1 (Algorithms 1–3 `\label{alg:hqc_encrypt}`, Table 1
`\label{HQC_para}`, `main.tex:97-163`) and end-to-end OptHQC
functional equivalence (`main.tex:53-57, 279`) of
*OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography* (`arXiv:2512.12904`).

## Main definitions

* `Papers.arxiv_2512_12904.binaryRM1`, `rm17Code`, `duplicatedRM17`: inner first-order binary
  Reed–Muller code `RM(1, 7) = [128, 8, 64]` and its `m`-fold periodic duplication via
  `TauCeti.periodicRepeat`.
* `Papers.arxiv_2512_12904.concatMap`, `concatCode`, `concatEncode`, `concatDecode`:
  concatenated outer RS + inner duplicated RM code and blockwise-inner-then-outer decoder
  (`main.tex:73, 98, 103`).
* `Papers.arxiv_2512_12904.hqcKeyGen`, `hqcEncrypt`, `hqcDecrypt`, `hqcDecryptLiteral`:
  HQC.KEM.KeyGen (Alg. 3), HQC.PKE.Encrypt (Alg. 1), repaired HQC.PKE.Decrypt (`v - u · y`),
  and literal source Alg. 2 (`v - u · s`).
* `Papers.arxiv_2512_12904.optHqcKeyGen`, `optHqcEncrypt`, `optHqcDecrypt`: OptHQC pipeline
  substituting the AVX2 threshold-aware word-rotation multiplier (`adaptiveWordMul`).

## Main results

* `Papers.arxiv_2512_12904.hqc1_rmCode_params`, `hqc3_hqc5_rmCode_params`: exact inner
  duplicated Reed–Muller parameters `[384, 8, 192]` (HQC-1) and `[640, 8, 320]` (HQC-3/HQC-5).
* `Papers.arxiv_2512_12904.hammingMinDist_concatCode_ge`,
  `concatDecode_concatEncode_add`: product minimum distance bound `d₁ · d₂` and pigeonhole
  bounded-distance decoding correctness for total bit errors `< (t₁ + 1) · (t₂ + 1)`.
* `Papers.arxiv_2512_12904.hqcDecrypt_inner_eq`, `hqcDecrypt_noise_weight_le_params`,
  `hqcDecrypt_hqcEncrypt_eq`: exact decryption cancellation, noise weight bound `2 ω ω_r + ω_e`,
  and deterministic decryption correctness for repaired HQC (`v - u · y`).
* `Papers.arxiv_2512_12904.hqcDecryptLiteral_counterexample`: concrete compiling
  counterexample showing the literal Algorithm 2 formula `v - u · s` (`main.tex:103, 124`) fails
  to cancel the public key `h` on a genuine linear code where repaired `v - u · y` recovers every
  message (`## Formalization Notes`).
* `Papers.arxiv_2512_12904.optHqcKeyGen_eq_hqcKeyGen`, `optHqcEncrypt_eq_hqcEncrypt`,
  `optHqcDecrypt_eq_hqcDecrypt`, `optHqcDecrypt_optHqcEncrypt_eq`,
  `optHqc_endToEnd_nonvacuity_witness`: end-to-end bit-for-bit OptHQC equivalence and joint
  non-vacuity witness across both sparse and dense scheduler branches.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2512_12904

/-! ### Inner duplicated first-order Reed–Muller code (`main.tex:98, 148-163`) -/

section DuplicatedReedMuller

/-- Evaluation map of degree-`≤ 1` affine Boolean functions
`(c₀, c) ↦ (x ↦ c₀ + ∑ j, c j * x j)` defining first-order binary Reed–Muller codes `RM(1, n)`. -/
def rm1Eval (n : ℕ) : (ZMod 2 × (Fin n → ZMod 2)) →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) where
  toFun p x := p.1 + ∑ j : Fin n, p.2 j * x j
  map_add' p q := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r p := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

/-- First-order binary Reed–Muller code `RM(1, n)` as a `TauCeti.LinearCode (ZMod 2)
(Fin n → ZMod 2)`. -/
def binaryRM1 (n : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.range (rm1Eval n)

private theorem zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- `rm1Eval n` is injective: an affine Boolean function determines `(c₀, c)` uniquely. -/
theorem rm1Eval_injective (n : ℕ) : Function.Injective (rm1Eval n) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨c₀, c⟩ h
  have h0 : c₀ = 0 := by
    have hv := congrFun h 0
    simpa [rm1Eval] using hv
  refine Prod.ext h0 ?_
  funext k
  have hk := congrFun h (Pi.single k (1 : ZMod 2))
  simp only [rm1Eval, LinearMap.coe_mk, AddHom.coe_mk, h0, zero_add, Pi.zero_apply] at hk
  have hsum :
      (∑ j : Fin n, c j * (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) j) = c k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  rwa [hsum] at hk

/-- First-order binary Reed–Muller code `RM(1, n)` has dimension `n + 1`. -/
theorem finrank_binaryRM1 (n : ℕ) :
    Module.finrank (ZMod 2) (binaryRM1 n) = n + 1 := by
  rw [binaryRM1, LinearMap.finrank_range_of_inj (rm1Eval_injective n),
    Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, add_comm]

/-- Every non-constant codeword `rm1Eval n (c₀, c)` (`c ≠ 0`) has exact Hamming weight
`2 ^ (n - 1)` (balanced across `0` and `1`). -/
theorem hammingNorm_rm1Eval_of_snd_ne_zero {n : ℕ} (c₀ : ZMod 2) {c : Fin n → ZMod 2}
    (hc : c ≠ 0) :
    hammingNorm (rm1Eval n (c₀, c)) = 2 ^ (n - 1) := by
  have hk_ex : ∃ k : Fin n, c k ≠ 0 := Function.ne_iff.mp hc
  obtain ⟨k, hk⟩ := hk_ex
  have hk1 : c k = 1 := (zmod2_eq_zero_or_one (c k)).resolve_left hk
  let flip : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x ↦ Function.update x k (x k + 1)
  have hflip_inv : Function.Involutive flip := by
    intro x
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp only [flip, Function.update_self, add_assoc]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, add_zero]
    · simp [flip, Function.update_of_ne hjk]
  have hflip_val : ∀ x : Fin n → ZMod 2,
      rm1Eval n (c₀, c) (flip x) = rm1Eval n (c₀, c) x + 1 := by
    intro x
    simp only [rm1Eval, LinearMap.coe_mk, AddHom.coe_mk]
    have hdiff :
        (∑ j : Fin n, c j * flip x j) = (∑ j : Fin n, c j * x j) + 1 := by
      have hsub :
          (∑ j : Fin n, c j * flip x j) - (∑ j : Fin n, c j * x j) = 1 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp only [flip, Function.update_self, hk1, one_mul, add_sub_cancel_left]
        · intro j _ hjk
          simp [flip, Function.update_of_ne hjk]
        · intro hnot
          exact absurd (Finset.mem_univ k) hnot
      exact eq_add_of_sub_eq' hsub
    rw [hdiff, add_assoc]
  let S₁ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ rm1Eval n (c₀, c) x ≠ 0
  let S₀ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ rm1Eval n (c₀, c) x = 0
  have hcard_eq : #S₁ = #S₀ := by
    refine Finset.card_bij (fun x _ ↦ flip x) ?_ ?_ ?_
    · intro x hx
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hv1 : rm1Eval n (c₀, c) x = 1 := (zmod2_eq_zero_or_one _).resolve_left hx
      rw [hflip_val, hv1]
      decide
    · intro a _ b _ hab
      exact hflip_inv.injective hab
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip_val, hy, zero_add]
      decide
  have hsum_card : #S₁ + #S₀ = 2 ^ n := by
    have hunion : #S₁ + #S₀ = #(Finset.univ : Finset (Fin n → ZMod 2)) := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (ne_or_eq (rm1Eval n (c₀, c) x) 0)
      · rw [Finset.disjoint_left]
        intro x hx1 hx0
        exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
    rw [hunion, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
  change #S₁ = 2 ^ (n - 1)
  omega

/-- First-order binary Reed–Muller code `RM(1, n)` (`1 ≤ n`) has exact minimum Hamming distance
`2 ^ (n - 1)`. -/
theorem hammingMinDist_binaryRM1 {n : ℕ} (hn : 1 ≤ n) :
    (binaryRM1 n : Set ((Fin n → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (n - 1) := by
  let e₀ : Fin n := ⟨0, by omega⟩
  have hne_e₀ : rm1Eval n (0, Pi.single e₀ 1) ≠ 0 := by
    intro h
    have heq : ((0 : ZMod 2), (Pi.single e₀ (1 : ZMod 2) : Fin n → ZMod 2)) = (0, 0) :=
      rm1Eval_injective n (by
        rw [show ((0 : ZMod 2), (0 : Fin n → ZMod 2)) = 0 from rfl, map_zero]
        exact h)
    have h1 : (Pi.single e₀ (1 : ZMod 2) : Fin n → ZMod 2) e₀ = 0 :=
      congrFun (congrArg Prod.snd heq) e₀
    simp at h1
  have hnt : (binaryRM1 n : Set ((Fin n → ZMod 2) → ZMod 2)).Nontrivial :=
    ⟨0, (binaryRM1 n).zero_mem, rm1Eval n (0, Pi.single e₀ 1),
      LinearMap.mem_range_self _ _, hne_e₀.symm⟩
  refine le_antisymm ?_ ?_
  · have hmem : rm1Eval n (0, Pi.single e₀ 1) ∈ (binaryRM1 n : Set _) :=
      LinearMap.mem_range_self _ _
    have hle := Set.hammingMinDist_le (C := (binaryRM1 n : Set _)) hmem (binaryRM1 n).zero_mem
      hne_e₀
    rw [hammingDist_zero_right, hammingNorm_rm1Eval_of_snd_ne_zero 0 (by
      intro h0
      have := congrFun h0 e₀
      simp at this)] at hle
    exact hle
  · rw [Set.le_hammingMinDist_iff hnt]
    intro u hu v hv huv
    have hdiff : v - u ∈ binaryRM1 n := (binaryRM1 n).sub_mem hv hu
    obtain ⟨⟨c₀, c⟩, hp⟩ := hdiff
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← hp]
    by_cases hc : c = 0
    · subst hc
      have hc0 : c₀ ≠ 0 := by
        intro h0
        subst h0
        have : v - u = 0 := by
          rw [← hp, show ((0 : ZMod 2), (0 : Fin n → ZMod 2)) = 0 from rfl, map_zero]
        exact huv (sub_eq_zero.mp this).symm
      have hc01 : c₀ = 1 := (zmod2_eq_zero_or_one c₀).resolve_left hc0
      subst hc01
      have hconst : rm1Eval n (1, 0) = fun _ ↦ (1 : ZMod 2) := by
        funext x
        simp [rm1Eval]
      rw [hconst]
      have hw : hammingNorm (fun _ : Fin n → ZMod 2 ↦ (1 : ZMod 2)) = 2 ^ n := by
        simp [hammingNorm, ZMod.card]
      rw [hw]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
    · rw [hammingNorm_rm1Eval_of_snd_ne_zero c₀ hc]

/-- Canonical coordinate equivalence `Fin 128 ≃ (Fin 7 → ZMod 2)` for `RM(1, 7)`. -/
noncomputable def rm17CoordEquiv : Fin 128 ≃ (Fin 7 → ZMod 2) :=
  ((Fintype.equivFin (Fin 7 → ZMod 2)).trans
    (finCongr (by simp [ZMod.card] : Fintype.card (Fin 7 → ZMod 2) = 128))).symm

/-- First-order binary Reed–Muller code `RM(1, 7)` indexed on `Fin 128`. -/
noncomputable def rm17Code : TauCeti.LinearCode (ZMod 2) (Fin 128) :=
  TauCeti.reindex (binaryRM1 7) rm17CoordEquiv

/-- `m`-fold duplicated `RM(1, 7)` inner code of length `128 * m` via `TauCeti.periodicRepeat`
(`main.tex:98, 156-158`). -/
noncomputable def duplicatedRM17 (m : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin (128 * m)) :=
  rm17Code.map (TauCeti.periodicRepeat (ZMod 2) 128 m)

/-- `RM(1, 7)` has dimension `8`. -/
theorem finrank_rm17Code : Module.finrank (ZMod 2) rm17Code = 8 := by
  rw [rm17Code, TauCeti.finrank_reindex, finrank_binaryRM1]

/-- `RM(1, 7)` has minimum Hamming distance `64`. -/
theorem hammingMinDist_rm17Code :
    (rm17Code : Set (Fin 128 → ZMod 2)).hammingMinDist = 64 := by
  rw [rm17Code, TauCeti.hammingMinDist_reindex, hammingMinDist_binaryRM1 (by decide)]
  decide

/-- `m`-fold duplicated `RM(1, 7)` (`m ≠ 0`) has dimension `8`. -/
theorem finrank_duplicatedRM17 (m : ℕ) [NeZero m] :
    Module.finrank (ZMod 2) (duplicatedRM17 m) = 8 := by
  rw [duplicatedRM17]
  have hrange :
      rm17Code.map (TauCeti.periodicRepeat (ZMod 2) 128 m) =
        LinearMap.range ((TauCeti.periodicRepeat (ZMod 2) 128 m).domRestrict rm17Code) := by
    ext x
    simp
  rw [hrange, LinearMap.finrank_range_of_inj fun a b hab ↦
    Subtype.ext (TauCeti.periodicRepeat_injective (ZMod 2) 128 m hab), finrank_rm17Code]

/-- `m`-fold duplicated `RM(1, 7)` (`m ≠ 0`) has minimum Hamming distance `m * 64`. -/
theorem hammingMinDist_duplicatedRM17 (m : ℕ) [NeZero m] :
    (duplicatedRM17 m : Set (Fin (128 * m) → ZMod 2)).hammingMinDist = m * 64 := by
  rw [duplicatedRM17, Submodule.map_coe, TauCeti.hammingMinDist_image_periodicRepeat,
    hammingMinDist_rm17Code]

/-- **HQC-1 inner duplicated Reed–Muller code (`[384, 8, 192]`, Table 1 `main.tex:156`)**:
3-fold duplication of `RM(1, 7)`. -/
theorem hqc1_rmCode_params :
    128 * 3 = 384 ∧
    Module.finrank (ZMod 2) (duplicatedRM17 3) = 8 ∧
    (duplicatedRM17 3 : Set (Fin (128 * 3) → ZMod 2)).hammingMinDist = 192 := by
  refine ⟨by decide, finrank_duplicatedRM17 3, ?_⟩
  rw [hammingMinDist_duplicatedRM17 3]

/-- **HQC-3 and HQC-5 inner duplicated Reed–Muller code (`[640, 8, 320]`, Table 1
`main.tex:157-158`)**: 5-fold duplication of `RM(1, 7)`. -/
theorem hqc3_hqc5_rmCode_params :
    128 * 5 = 640 ∧
    Module.finrank (ZMod 2) (duplicatedRM17 5) = 8 ∧
    (duplicatedRM17 5 : Set (Fin (128 * 5) → ZMod 2)).hammingMinDist = 320 := by
  refine ⟨by decide, finrank_duplicatedRM17 5, ?_⟩
  rw [hammingMinDist_duplicatedRM17 5]

end DuplicatedReedMuller

/-! ### Concatenated code minimum distance and bounded-distance decoding (`main.tex:73, 98, 103`) -/

section ConcatenatedCode

/-- `(ZMod 2)`-linear concatenation map applying an inner encoder `encIn` coordinatewise across
all `n₁` outer symbols. -/
def concatMap {E : Type*} [AddCommMonoid E] [Module (ZMod 2) E] {n₁ n₂ : ℕ}
    (encIn : E →ₗ[ZMod 2] (Fin n₂ → ZMod 2)) :
    (Fin n₁ → E) →ₗ[ZMod 2] (Fin n₁ × Fin n₂ → ZMod 2) where
  toFun c p := encIn (c p.1) p.2
  map_add' c₁ c₂ := by
    ext ⟨i, j⟩
    simp
  map_smul' r c := by
    ext ⟨i, j⟩
    simp

/-- Concatenated binary linear code formed from an outer `E`-linear code `C_out` and inner
`(ZMod 2)`-linear encoder `encIn`. -/
def concatCode {E : Type*} [Field E] [Module (ZMod 2) E] {n₁ n₂ : ℕ}
    (C_out : TauCeti.LinearCode E (Fin n₁))
    (encIn : E →ₗ[ZMod 2] (Fin n₂ → ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Fin n₁ × Fin n₂) :=
  (C_out.restrictScalars (ZMod 2)).map (concatMap encIn)

/-- Decompose Hamming weight on `Fin n₁ × Fin n₂ → α` as the sum of block Hamming weights. -/
theorem hammingNorm_prod_eq_sum {α : Type*} [Zero α] [DecidableEq α] {n₁ n₂ : ℕ}
    (w : Fin n₁ × Fin n₂ → α) :
    hammingNorm w = ∑ i : Fin n₁, hammingNorm (fun j : Fin n₂ ↦ w (i, j)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- Product weight lower bound for any codeword `concatMap encIn c`. -/
theorem mul_le_hammingNorm_concatMap {E : Type*} [AddCommMonoid E] [Module (ZMod 2) E]
    [DecidableEq E] {n₁ n₂ d₂ : ℕ} (encIn : E →ₗ[ZMod 2] (Fin n₂ → ZMod 2))
    (hd₂ : ∀ x : E, x ≠ 0 → d₂ ≤ hammingNorm (encIn x)) (c : Fin n₁ → E) :
    hammingNorm c * d₂ ≤ hammingNorm (concatMap encIn c) := by
  have hsum :
      hammingNorm (concatMap encIn c) = ∑ i : Fin n₁, hammingNorm (encIn (c i)) := by
    simpa [concatMap] using hammingNorm_prod_eq_sum (concatMap encIn c)
  rw [hsum]
  let supp := Finset.univ.filter fun i : Fin n₁ ↦ c i ≠ 0
  calc hammingNorm c * d₂
      = ∑ _i ∈ supp, d₂ := by simp [supp, hammingNorm]
    _ ≤ ∑ i ∈ supp, hammingNorm (encIn (c i)) :=
        Finset.sum_le_sum fun i hi ↦ hd₂ (c i) (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n₁, hammingNorm (encIn (c i)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Concatenated code minimum distance bound**: if every nonzero codeword of `C_out` has weight
`≥ d₁` and every nonzero inner codeword `encIn x` has weight `≥ d₂`, then every nonzero
concatenated codeword has weight `≥ d₁ * d₂` (hence `hammingMinDist ≥ d₁ * d₂`). -/
theorem hammingMinDist_concatCode_ge {E : Type*} [Field E] [Module (ZMod 2) E] [DecidableEq E]
    {n₁ n₂ d₁ d₂ : ℕ} {C_out : TauCeti.LinearCode E (Fin n₁)}
    (hnt : (C_out : Set (Fin n₁ → E)).Nontrivial)
    (hd₁ : d₁ ≤ (C_out : Set (Fin n₁ → E)).hammingMinDist)
    (encIn : E →ₗ[ZMod 2] (Fin n₂ → ZMod 2)) (hd₂_pos : 0 < d₂)
    (hd₂ : ∀ x : E, x ≠ 0 → d₂ ≤ hammingNorm (encIn x)) :
    d₁ * d₂ ≤ (concatCode C_out encIn : Set (Fin n₁ × Fin n₂ → ZMod 2)).hammingMinDist := by
  have hinj_in : Function.Injective encIn := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hle := hd₂ x hx0
    rw [hx, hammingNorm_zero] at hle
    omega
  have hinj_concat : Function.Injective (concatMap (n₁ := n₁) encIn) := by
    intro c₁ c₂ h
    funext i
    apply hinj_in
    funext j
    exact congrFun h (i, j)
  have hnt_concat : (concatCode C_out encIn : Set (Fin n₁ × Fin n₂ → ZMod 2)).Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    exact ⟨concatMap encIn a, Submodule.mem_map_of_mem ha,
      concatMap encIn b, Submodule.mem_map_of_mem hb, hinj_concat.ne hab⟩
  rw [Set.le_hammingMinDist_iff hnt_concat]
  intro u hu v hv huv
  obtain ⟨c₁, hc₁, rfl⟩ := hu
  obtain ⟨c₂, hc₂, rfl⟩ := hv
  have hcne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ huv (h ▸ rfl)
  have hc_mem : c₂ - c₁ ∈ C_out := C_out.sub_mem hc₂ hc₁
  have hdist_eq : hammingDist (concatMap encIn c₁) (concatMap encIn c₂) =
      hammingNorm (concatMap encIn (c₂ - c₁)) := by
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub]
  rw [hdist_eq]
  have hw1 : d₁ ≤ hammingNorm (c₂ - c₁) := by
    have h0 : (0 : Fin n₁ → E) ∈ (C_out : Set (Fin n₁ → E)) := C_out.zero_mem
    have hmin := Set.hammingMinDist_le (C := (C_out : Set (Fin n₁ → E))) hc_mem h0 hcne
    rw [hammingDist_zero_right] at hmin
    exact hd₁.trans hmin
  exact (Nat.mul_le_mul_right d₂ hw1).trans (mul_le_hammingNorm_concatMap encIn hd₂ (c₂ - c₁))

/-- Concatenated encoder composing outer encoder `encOut` and inner encoder `encIn`. -/
def concatEncode {M E : Type*} {n₁ n₂ : ℕ}
    (encOut : M → (Fin n₁ → E)) (encIn : E → (Fin n₂ → ZMod 2)) (m : M) :
    Fin n₁ × Fin n₂ → ZMod 2 :=
  fun p ↦ encIn (encOut m p.1) p.2

/-- Concatenated decoder applying the inner decoder `decIn` blockwise (RM) followed by the outer
decoder `decOut` (RS) (`main.tex:73, 103`). -/
def concatDecode {M E : Type*} {n₁ n₂ : ℕ}
    (decOut : (Fin n₁ → E) → M) (decIn : (Fin n₂ → ZMod 2) → E)
    (y : Fin n₁ × Fin n₂ → ZMod 2) : M :=
  decOut fun i ↦ decIn fun j ↦ y (i, j)

/-- **Concatenated bounded-distance decoding correctness (`main.tex:73, 103`)**:
if `decIn` corrects up to `t₂` bit errors per inner block and `decOut` corrects up to `t₁` outer
symbol errors, then `concatDecode` recovers `m` whenever the total binary error weight satisfies
`hammingNorm err < (t₁ + 1) * (t₂ + 1)`. -/
theorem concatDecode_concatEncode_add {M E : Type*} [AddCommGroup E] [DecidableEq E]
    {n₁ n₂ t₁ t₂ : ℕ}
    (encOut : M → (Fin n₁ → E)) (decOut : (Fin n₁ → E) → M)
    (hOut : ∀ (m : M) (e : Fin n₁ → E), hammingNorm e ≤ t₁ → decOut (encOut m + e) = m)
    (encIn : E → (Fin n₂ → ZMod 2)) (decIn : (Fin n₂ → ZMod 2) → E)
    (hIn : ∀ (x : E) (e : Fin n₂ → ZMod 2), hammingNorm e ≤ t₂ → decIn (encIn x + e) = x)
    (m : M) (err : Fin n₁ × Fin n₂ → ZMod 2)
    (herr : hammingNorm err < (t₁ + 1) * (t₂ + 1)) :
    concatDecode decOut decIn (concatEncode encOut encIn m + err) = m := by
  let blockErr : Fin n₁ → Fin n₂ → ZMod 2 := fun i j ↦ err (i, j)
  let bad : Finset (Fin n₁) := Finset.univ.filter fun i ↦ t₂ < hammingNorm (blockErr i)
  have hbad_bound : #bad * (t₂ + 1) ≤ hammingNorm err := by
    rw [hammingNorm_prod_eq_sum]
    calc #bad * (t₂ + 1)
        = ∑ _i ∈ bad, (t₂ + 1) := by simp
      _ ≤ ∑ i ∈ bad, hammingNorm (blockErr i) :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin n₁, hammingNorm (blockErr i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hbad_le : #bad ≤ t₁ := by
    have hlt : #bad * (t₂ + 1) < (t₁ + 1) * (t₂ + 1) := lt_of_le_of_lt hbad_bound herr
    have hlt' : #bad < t₁ + 1 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  let symErr : Fin n₁ → E :=
    fun i ↦ decIn (encIn (encOut m i) + blockErr i) - encOut m i
  have hsym_sub : (Finset.univ.filter fun i : Fin n₁ ↦ symErr i ≠ 0) ⊆ bad := by
    intro i hi
    have hne : symErr i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hle
    have hok : decIn (encIn (encOut m i) + blockErr i) = encOut m i :=
      hIn (encOut m i) (blockErr i) (by omega)
    exact hne (sub_eq_zero.mpr hok)
  have hsym_le : hammingNorm symErr ≤ t₁ :=
    (Finset.card_le_card hsym_sub).trans hbad_le
  have hrec : (fun i : Fin n₁ ↦ decIn fun j ↦ (concatEncode encOut encIn m + err) (i, j)) =
      encOut m + symErr := by
    funext i
    simp only [Pi.add_apply, symErr, add_sub_cancel]
    rfl
  unfold concatDecode
  rw [hrec]
  exact hOut m symErr hsym_le

/-- Zero-pad a concatenated binary codeword `Fin n₁ × Fin n₂ → ZMod 2` into `CyclicPolyRing N`. -/
noncomputable def padToPoly {N n₁ n₂ : ℕ} [NeZero N]
    (x : Fin n₁ × Fin n₂ → ZMod 2) : CyclicPolyRing N :=
  vecToPoly N fun k : Fin N ↦
    if h : k.val < n₁ * n₂ then
      if h2 : 0 < n₂ then
        x (⟨k.val / n₂, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
          ⟨k.val % n₂, Nat.mod_lt _ h2⟩)
      else 0
    else 0

/-- Extract the active `n₁ * n₂` concatenated codeword coordinates from `CyclicPolyRing N`. -/
noncomputable def truncFromPoly {N n₁ n₂ : ℕ} [NeZero N] (hle : n₁ * n₂ ≤ N)
    (a : CyclicPolyRing N) : Fin n₁ × Fin n₂ → ZMod 2 :=
  fun p ↦ polyToVec N a ⟨p.1.val * n₂ + p.2.val, by
    have h1 : (p.1.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ p.1.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega⟩

/-- `truncFromPoly` is left-inverse to `padToPoly`. -/
theorem truncFromPoly_padToPoly {N n₁ n₂ : ℕ} [NeZero N] (hle : n₁ * n₂ ≤ N)
    (x : Fin n₁ × Fin n₂ → ZMod 2) :
    truncFromPoly hle (padToPoly x) = x := by
  funext ⟨i, j⟩
  unfold truncFromPoly padToPoly
  rw [polyToVec_vecToPoly]
  have h2 : 0 < n₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlt : i.val * n₂ + j.val < n₁ * n₂ := by
    have h1 : (i.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ i.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega
  simp only [hlt, h2, dite_true]
  congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (i.val * n₂ + j.val) / n₂ = i.val
    rw [mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt j.isLt, add_zero]
  · change (i.val * n₂ + j.val) % n₂ = j.val
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- `truncFromPoly` is additive. -/
theorem truncFromPoly_add {N n₁ n₂ : ℕ} [NeZero N] (hle : n₁ * n₂ ≤ N)
    (a b : CyclicPolyRing N) :
    truncFromPoly hle (a + b) = truncFromPoly hle a + truncFromPoly hle b := by
  funext p
  simp [truncFromPoly]

/-- Truncating to the active `n₁ * n₂` coordinates does not increase Hamming weight. -/
theorem hammingNorm_truncFromPoly_le {N n₁ n₂ : ℕ} [NeZero N] (hle : n₁ * n₂ ≤ N)
    (a : CyclicPolyRing N) :
    hammingNorm (truncFromPoly hle a) ≤ polyWeight a := by
  let emb : Fin n₁ × Fin n₂ → Fin N := fun p ↦ ⟨p.1.val * n₂ + p.2.val, by
    have h1 : (p.1.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ p.1.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega⟩
  have hemb_inj : Function.Injective emb := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hval : i₁.val * n₂ + j₁.val = i₂.val * n₂ + j₂.val := congrArg Fin.val h
    have h2 : 0 < n₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
    have hi : i₁.val = i₂.val := by
      have hq := congrArg (· / n₂) hval
      rwa [mul_comm i₁.val n₂, mul_comm i₂.val n₂, Nat.mul_add_div h2,
        Nat.div_eq_of_lt j₁.isLt, add_zero, Nat.mul_add_div h2,
        Nat.div_eq_of_lt j₂.isLt, add_zero] at hq
    have hj : j₁.val = j₂.val := by
      have hr := congrArg (· % n₂) hval
      rwa [mul_comm i₁.val n₂, mul_comm i₂.val n₂, Nat.mul_add_mod,
        Nat.mod_eq_of_lt j₁.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt] at hr
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  have hsub :
      (Finset.univ.filter fun p : Fin n₁ × Fin n₂ ↦ truncFromPoly hle a p ≠ 0).image emb ⊆
        polySupport a := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [mem_polySupport_iff]
    exact (Finset.mem_filter.mp hp).2
  calc hammingNorm (truncFromPoly hle a)
      = #((Finset.univ.filter fun p ↦ truncFromPoly hle a p ≠ 0).image emb) :=
        (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ #(polySupport a) := Finset.card_le_card hsub
    _ = polyWeight a := card_polySupport a

end ConcatenatedCode

/-! ### HQC Algorithms 1–3, OptHQC Equivalence, and Algorithm 2 Analysis (`main.tex:103-145`) -/

section HqcAlgorithms

/-- **Algorithm 3 (`\label{alg:hqc_keygen}`, `main.tex:134-145`)**:
HQC.KEM.KeyGen constructs `sk = (x, y, σ)` and `pk = (h, x + h · y)`. -/
noncomputable def hqcKeyGen {N : ℕ} {σType : Type*} (h x y : CyclicPolyRing N) (σ : σType) :
    HqcPublicKey N × HqcSecretKey N σType :=
  (⟨h, x + h * y⟩, ⟨x, y, σ⟩)

/-- **Algorithm 1 (`\label{alg:hqc_encrypt}`, `main.tex:106-117`)**:
HQC.PKE.Encrypt computes `u = r₁ + h · r₂` and `v = enc m + s · r₂ + e`. -/
noncomputable def hqcEncrypt {N : ℕ} {M : Type*} (enc : M → CyclicPolyRing N)
    (pk : HqcPublicKey N) (m : M) (r₁ r₂ e : CyclicPolyRing N) : HqcCiphertext N :=
  ⟨r₁ + pk.h * r₂, enc m + pk.s * r₂ + e⟩

/-- **Repaired Algorithm 2 (`\label{alg:hqc_decrypt}`, `main.tex:119-126`)**:
HQC.PKE.Decrypt computes `dec (v - u · y)` using secret-key component `y` (see
`hqcDecryptLiteral_counterexample` and `README.md ## Formalization Notes` regarding the
source text's typographical `v - u · s` at `main.tex:103, 124`). -/
noncomputable def hqcDecrypt {N : ℕ} {M σType : Type*} (dec : CyclicPolyRing N → M)
    (sk : HqcSecretKey N σType) (c : HqcCiphertext N) : M :=
  dec (c.v - c.u * sk.y)

/-- **Literal Algorithm 2 (`main.tex:103, 124`)**:
verbatim formula `dec (v - u · s)` written in the source paper's background pseudocode. -/
noncomputable def hqcDecryptLiteral {N : ℕ} {M : Type*} (dec : CyclicPolyRing N → M)
    (pk : HqcPublicKey N) (c : HqcCiphertext N) : M :=
  dec (c.v - c.u * pk.s)

/-- Exact algebraic cancellation for repaired HQC decryption:
`v - u · y = enc m + (x · r₂ - r₁ · y + e)`. -/
theorem hqcDecrypt_inner_eq {N : ℕ} {M σType : Type*} (enc : M → CyclicPolyRing N)
    (h x y r₁ r₂ e : CyclicPolyRing N) (σ : σType) (m : M) :
    let (pk, sk) := hqcKeyGen h x y σ
    let c := hqcEncrypt enc pk m r₁ r₂ e
    c.v - c.u * sk.y = enc m + (x * r₂ - r₁ * y + e) := by
  dsimp only [hqcKeyGen, hqcEncrypt]
  ring

/-- Upper bound on the HQC decryption noise weight using Equation (1) submultiplicativity
(`PolyMul.polyWeight_mul_le`). -/
theorem hqcDecrypt_noise_weight_le {N : ℕ} [NeZero N] (x y r₁ r₂ e : CyclicPolyRing N) :
    polyWeight (x * r₂ - r₁ * y + e) ≤
      polyWeight x * polyWeight r₂ + polyWeight r₁ * polyWeight y + polyWeight e := by
  calc polyWeight (x * r₂ - r₁ * y + e)
      ≤ polyWeight (x * r₂ - r₁ * y) + polyWeight e := polyWeight_add_le _ _
    _ ≤ (polyWeight (x * r₂) + polyWeight (r₁ * y)) + polyWeight e :=
        Nat.add_le_add_right (polyWeight_sub_le _ _) _
    _ ≤ (polyWeight x * polyWeight r₂ + polyWeight r₁ * polyWeight y) + polyWeight e :=
        Nat.add_le_add_right
          (Nat.add_le_add (polyWeight_mul_le x r₂) (polyWeight_mul_le r₁ y)) _

/-- Parameterized noise weight bound under Algorithm 1 & 3 weight constraints
`ω(x) = ω(y) = ω`, `ω(r₁) = ω(r₂) = ω_r`, `ω(e) = ω_e`:
`ω(x · r₂ - r₁ · y + e) ≤ 2 · ω · ω_r + ω_e`. -/
theorem hqcDecrypt_noise_weight_le_params {N : ℕ} [NeZero N] {ω ω_r ω_e : ℕ}
    {x y r₁ r₂ e : CyclicPolyRing N}
    (hx : polyWeight x = ω) (hy : polyWeight y = ω)
    (hr₁ : polyWeight r₁ = ω_r) (hr₂ : polyWeight r₂ = ω_r) (he : polyWeight e = ω_e) :
    polyWeight (x * r₂ - r₁ * y + e) ≤ 2 * ω * ω_r + ω_e := by
  have h := hqcDecrypt_noise_weight_le x y r₁ r₂ e
  rw [hx, hy, hr₁, hr₂, he] at h
  calc polyWeight (x * r₂ - r₁ * y + e)
      ≤ ω * ω_r + ω_r * ω + ω_e := h
    _ = 2 * ω * ω_r + ω_e := by ring

/-- **HQC PKE decryption correctness (repaired Algorithm 2)**: whenever `dec` corrects errors up
to Hamming weight `δ` and the realized decryption noise `x · r₂ - r₁ · y + e` has weight `≤ δ`,
`hqcDecrypt` recovers `m` exactly. -/
theorem hqcDecrypt_hqcEncrypt_eq {N δ : ℕ} [NeZero N] {M σType : Type*}
    (enc : M → CyclicPolyRing N) (dec : CyclicPolyRing N → M)
    (hdec : ∀ (m : M) (err : CyclicPolyRing N), polyWeight err ≤ δ → dec (enc m + err) = m)
    (h x y r₁ r₂ e : CyclicPolyRing N) (σ : σType) (m : M)
    (hnoise : polyWeight (x * r₂ - r₁ * y + e) ≤ δ) :
    let (pk, sk) := hqcKeyGen h x y σ
    hqcDecrypt dec sk (hqcEncrypt enc pk m r₁ r₂ e) = m := by
  have hinner := hqcDecrypt_inner_eq enc h x y r₁ r₂ e σ m
  dsimp only [hqcDecrypt] at hinner ⊢
  rw [hinner]
  exact hdec m _ hnoise

/-- **Worst-case parameter-regime HQC correctness**: whenever `2 * ω * ω_r + ω_e ≤ δ`, every
fixed-weight draw `(x, y, r₁, r₂, e)` decrypts deterministically with zero decoding failure. -/
theorem hqcDecrypt_hqcEncrypt_of_params {N δ ω ω_r ω_e : ℕ} [NeZero N] {M σType : Type*}
    (enc : M → CyclicPolyRing N) (dec : CyclicPolyRing N → M)
    (hdec : ∀ (m : M) (err : CyclicPolyRing N), polyWeight err ≤ δ → dec (enc m + err) = m)
    (h x y r₁ r₂ e : CyclicPolyRing N) (σ : σType) (m : M)
    (hx : polyWeight x = ω) (hy : polyWeight y = ω)
    (hr₁ : polyWeight r₁ = ω_r) (hr₂ : polyWeight r₂ = ω_r) (he : polyWeight e = ω_e)
    (hparam : 2 * ω * ω_r + ω_e ≤ δ) :
    let (pk, sk) := hqcKeyGen h x y σ
    hqcDecrypt dec sk (hqcEncrypt enc pk m r₁ r₂ e) = m :=
  hqcDecrypt_hqcEncrypt_eq enc dec hdec h x y r₁ r₂ e σ m
    ((hqcDecrypt_noise_weight_le_params hx hy hr₁ hr₂ he).trans hparam)

/-- **Algebraic expansion of literal Algorithm 2 (`v - u · s`, `main.tex:103, 124`)**:
computing `v - u · s` fails to cancel the public polynomial `h`, leaving residual error
`(1 - h) · s · r₂ - r₁ · s + e`. -/
theorem hqcDecryptLiteral_inner_eq {N : ℕ} {M σType : Type*} (enc : M → CyclicPolyRing N)
    (h x y r₁ r₂ e : CyclicPolyRing N) (σ : σType) (m : M) :
    let (pk, _) := hqcKeyGen h x y σ
    let c := hqcEncrypt enc pk m r₁ r₂ e
    c.v - c.u * pk.s = enc m + ((1 - h) * pk.s * r₂ - r₁ * pk.s + e) := by
  dsimp only [hqcKeyGen, hqcEncrypt]
  ring

/-- 7-bit binary repetition encoder into `CyclicPolyRing 7`, used for concrete non-vacuity and
the Algorithm 2 counterexample (`N = 7`, `[7, 1, 7]`, decoding radius `δ = 3`). -/
noncomputable def rep7Encode (b : ZMod 2) : CyclicPolyRing 7 :=
  vecToPoly 7 fun _ ↦ b

/-- Majority-vote bounded-distance decoder for the `[7, 1, 7]` repetition code (`δ = 3`). -/
noncomputable def rep7Decode (c : CyclicPolyRing 7) : ZMod 2 :=
  if 4 ≤ polyWeight c then 1 else 0

/-- `rep7Decode` corrects every error of Hamming weight `≤ 3`. -/
theorem rep7Decode_correct (b : ZMod 2) (err : CyclicPolyRing 7) (herr : polyWeight err ≤ 3) :
    rep7Decode (rep7Encode b + err) = b := by
  unfold rep7Decode rep7Encode
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · have h0 : vecToPoly 7 (fun _ : Fin 7 ↦ (0 : ZMod 2)) = 0 := map_zero (vecToPoly 7)
    rw [h0, zero_add]
    have hnot : ¬ (4 ≤ polyWeight err) := by omega
    simp only [hnot, ↓reduceIte]
  · have h1 : polyWeight (vecToPoly 7 (fun _ : Fin 7 ↦ (1 : ZMod 2))) = 7 := by
      rw [polyWeight_vecToPoly]
      decide
    have htri := polyWeight_add_le (vecToPoly 7 (fun _ : Fin 7 ↦ (1 : ZMod 2)) + err) err
    have hcancel :
        vecToPoly 7 (fun _ : Fin 7 ↦ (1 : ZMod 2)) + err + err =
          vecToPoly 7 (fun _ : Fin 7 ↦ (1 : ZMod 2)) := by
      rw [add_assoc, ← sub_eq_add_cyclicPolyRing err err, sub_self, add_zero]
    rw [hcancel, h1] at htri
    have hge : 4 ≤ polyWeight (vecToPoly 7 (fun _ : Fin 7 ↦ (1 : ZMod 2)) + err) := by omega
    simp only [hge, ↓reduceIte]

private theorem polyWeight_vecToPoly_fin7 (v : Fin 7 → ZMod 2) :
    polyWeight (vecToPoly 7 v) = hammingNorm v :=
  polyWeight_vecToPoly v

/-- **Compiling counterexample to literal Algorithm 2 (`v - u · s`, `main.tex:103, 124`)**:
on `R_7 = F_2[X] / (X^7 - 1)` with the genuine `[7, 1, 7]` repetition code (radius `δ = 3`),
weights `ω = 1`, `ω_r = 1`, `ω_e = 0` (`2 ω ω_r + ω_e = 2 ≤ 3 = δ`), and dense public key
`h = 1 + X + X^2 + X^3 + X^5`, repaired HQC decryption (`v - u · y`) recovers every message
`m : ZMod 2`, whereas the literal source formula `v - u · s` fails for every message `m`. -/
theorem hqcDecryptLiteral_counterexample :
    ∃ (h x y r₁ r₂ e : CyclicPolyRing 7),
      polyWeight x = 1 ∧ polyWeight y = 1 ∧
      polyWeight r₁ = 1 ∧ polyWeight r₂ = 1 ∧ polyWeight e = 0 ∧
      2 * polyWeight x * polyWeight r₁ + polyWeight e ≤ 3 ∧
      ∀ (m : ZMod 2),
        let (pk, sk) := hqcKeyGen h x y ()
        let c := hqcEncrypt rep7Encode pk m r₁ r₂ e
        hqcDecrypt rep7Decode sk c = m ∧
        hqcDecryptLiteral rep7Decode pk c ≠ m := by
  let hv : Fin 7 → ZMod 2 := ![1, 1, 1, 1, 0, 1, 0]
  let xv : Fin 7 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0]
  let rv : Fin 7 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 0]
  let h : CyclicPolyRing 7 := vecToPoly 7 hv
  let x : CyclicPolyRing 7 := vecToPoly 7 xv
  let y : CyclicPolyRing 7 := vecToPoly 7 xv
  let r₁ : CyclicPolyRing 7 := vecToPoly 7 rv
  let r₂ : CyclicPolyRing 7 := vecToPoly 7 rv
  let e : CyclicPolyRing 7 := 0
  have hx1 : polyWeight x = 1 := by rw [polyWeight_vecToPoly_fin7]; decide
  have hy1 : polyWeight y = 1 := hx1
  have hr1 : polyWeight r₁ = 1 := by rw [polyWeight_vecToPoly_fin7]; decide
  have hr2 : polyWeight r₂ = 1 := hr1
  have he0 : polyWeight e = 0 := polyWeight_zero
  refine ⟨h, x, y, r₁, r₂, e, hx1, hy1, hr1, hr2, he0, by rw [hx1, hr1, he0]; decide, fun m ↦ ?_⟩
  refine ⟨hqcDecrypt_hqcEncrypt_of_params rep7Encode rep7Decode rep7Decode_correct h x y r₁ r₂ e
    () m hx1 hy1 hr1 hr2 he0 (by decide), ?_⟩
  -- Compute literal residual error `(1 - h) * s * r₂ - r₁ * s + e` algebraically in `R_7`
  dsimp only [hqcDecryptLiteral, hqcKeyGen, hqcEncrypt]
  have hlit_err :
      rep7Encode m + (x + h * y) * r₂ + e - (r₁ + h * r₂) * (x + h * y) =
        rep7Encode m + vecToPoly 7 (![1, 0, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) := by
    let X : CyclicPolyRing 7 := cyclicX 7
    have hX7 : X ^ 7 = 1 := by
      apply (polyToVec 7).injective
      rw [← mul_one (X ^ 7), polyToVec_X_pow_mul]
      funext j
      rw [cyclicShiftPow_apply]
      exact congrArg (polyToVec 7 1) (Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt]))
    have h2 : (2 : CyclicPolyRing 7) = 0 := by
      rw [← one_add_one_eq_two, ← sub_eq_add_cyclicPolyRing, sub_self]
    have hxv : xv = Pi.single (0 : Fin 7) (1 : ZMod 2) := by decide
    have hrv : rv = Pi.single (1 : Fin 7) (1 : ZMod 2) := by decide
    have hhv : hv = Pi.single (0 : Fin 7) (1 : ZMod 2) + Pi.single 1 1 + Pi.single 2 1 +
        Pi.single 3 1 + Pi.single 5 1 := by decide
    have herrv : (![1, 0, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) =
        Pi.single (0 : Fin 7) (1 : ZMod 2) + Pi.single 2 1 + Pi.single 5 1 +
        Pi.single 6 1 := by decide
    have hx_eq_one : x = 1 := by
      change vecToPoly 7 xv = 1
      rw [hxv, vecToPoly_single_one]
      simp
    have hy_eq_one : y = 1 := hx_eq_one
    have hr_eq_X : r₁ = X := by
      change vecToPoly 7 rv = X
      rw [hrv, vecToPoly_single_one]
      simp [X]
    have hr2_eq_X : r₂ = X := hr_eq_X
    have hh_eq : h = 1 + X + X ^ 2 + X ^ 3 + X ^ 5 := by
      change vecToPoly 7 hv = _
      rw [hhv, map_add, map_add, map_add, map_add, vecToPoly_single_one, vecToPoly_single_one,
        vecToPoly_single_one, vecToPoly_single_one, vecToPoly_single_one]
      simp [X]
    have herr_eq :
        vecToPoly 7 (![1, 0, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) = 1 + X ^ 2 + X ^ 5 + X ^ 6 := by
      rw [herrv, map_add, map_add, map_add, vecToPoly_single_one, vecToPoly_single_one,
        vecToPoly_single_one, vecToPoly_single_one]
      simp [X]
    rw [hx_eq_one, hy_eq_one, hr_eq_X, hr2_eq_X, herr_eq]
    have hexpand :
        rep7Encode m + (1 + h * 1) * X + e - (X + h * X) * (1 + h * 1) =
          rep7Encode m + X * ((1 + h) + (1 + h) * (1 + h)) := by
      simp only [e, add_zero, mul_one]
      rw [sub_eq_add_cyclicPolyRing]
      ring
    rw [hexpand]
    congr 1
    have h1h : 1 + h = X + X ^ 2 + X ^ 3 + X ^ 5 := by
      rw [hh_eq]
      linear_combination h2
    have hsq :
        (X + X ^ 2 + X ^ 3 + X ^ 5) * (X + X ^ 2 + X ^ 3 + X ^ 5) =
          X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6 := by
      linear_combination (X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8) * h2 + X ^ 3 * hX7
    rw [h1h, hsq]
    linear_combination (X ^ 3 + X ^ 4) * h2 + hX7
  rw [hlit_err]
  unfold rep7Decode rep7Encode
  rcases zmod2_eq_zero_or_one m with rfl | rfl
  · have h0 : vecToPoly 7 (fun _ : Fin 7 ↦ (0 : ZMod 2)) = 0 := map_zero (vecToPoly 7)
    rw [h0, zero_add, polyWeight_vecToPoly_fin7]
    decide
  · rw [← map_add, polyWeight_vecToPoly_fin7]
    decide

/-! ### End-to-end OptHQC pipeline equivalence (`main.tex:53-57, 279`) -/

/-- OptHQC KeyGen substituting the AVX2 threshold-aware word-rotation multiplier
`adaptiveWordMul` for dense-by-sparse polynomial multiplication (`main.tex:54, 194, 221-225`). -/
noncomputable def optHqcKeyGen {N : ℕ} [NeZero N] {σType : Type*} (τ : ℕ)
    (h x y : CyclicPolyRing N) (σ : σType) :
    HqcPublicKey N × HqcSecretKey N σType :=
  let hy := adaptiveWordMul 64 (avx2WordCount N) τ (le_avx2WordCount_mul_64 N) h y
  (⟨h, x + hy⟩, ⟨x, y, σ⟩)

/-- OptHQC Encrypt substituting `adaptiveWordMul` for `h · r₂` and `s · r₂`
(`main.tex:54, 194, 221-225`). -/
noncomputable def optHqcEncrypt {N : ℕ} [NeZero N] {M : Type*} (τ : ℕ)
    (enc : M → CyclicPolyRing N) (pk : HqcPublicKey N)
    (m : M) (r₁ r₂ e : CyclicPolyRing N) : HqcCiphertext N :=
  let hr₂ := adaptiveWordMul 64 (avx2WordCount N) τ (le_avx2WordCount_mul_64 N) pk.h r₂
  let sr₂ := adaptiveWordMul 64 (avx2WordCount N) τ (le_avx2WordCount_mul_64 N) pk.s r₂
  ⟨r₁ + hr₂, enc m + sr₂ + e⟩

/-- OptHQC Decrypt substituting `adaptiveWordMul` for `u · y` (`main.tex:54, 194, 221-225`). -/
noncomputable def optHqcDecrypt {N : ℕ} [NeZero N] {M σType : Type*} (τ : ℕ)
    (dec : CyclicPolyRing N → M) (sk : HqcSecretKey N σType) (c : HqcCiphertext N) : M :=
  let uy := adaptiveWordMul 64 (avx2WordCount N) τ (le_avx2WordCount_mul_64 N) c.u sk.y
  dec (c.v - uy)

/-- **OptHQC KeyGen bit-for-bit equivalence**: `optHqcKeyGen` produces the exact same keypair as
`hqcKeyGen` for every sparsity threshold `τ`. -/
theorem optHqcKeyGen_eq_hqcKeyGen {N : ℕ} [NeZero N] {σType : Type*} (τ : ℕ)
    (h x y : CyclicPolyRing N) (σ : σType) :
    optHqcKeyGen τ h x y σ = hqcKeyGen h x y σ := by
  unfold optHqcKeyGen hqcKeyGen
  rw [adaptiveWordMul_avx2_eq_mul]

/-- **OptHQC Encrypt bit-for-bit equivalence**: `optHqcEncrypt` produces the exact same
ciphertext as `hqcEncrypt` for every sparsity threshold `τ`. -/
theorem optHqcEncrypt_eq_hqcEncrypt {N : ℕ} [NeZero N] {M : Type*} (τ : ℕ)
    (enc : M → CyclicPolyRing N) (pk : HqcPublicKey N)
    (m : M) (r₁ r₂ e : CyclicPolyRing N) :
    optHqcEncrypt τ enc pk m r₁ r₂ e = hqcEncrypt enc pk m r₁ r₂ e := by
  unfold optHqcEncrypt hqcEncrypt
  rw [adaptiveWordMul_avx2_eq_mul, adaptiveWordMul_avx2_eq_mul]

/-- **OptHQC Decrypt bit-for-bit equivalence**: `optHqcDecrypt` produces the exact same output as
`hqcDecrypt` for every sparsity threshold `τ`. -/
theorem optHqcDecrypt_eq_hqcDecrypt {N : ℕ} [NeZero N] {M σType : Type*} (τ : ℕ)
    (dec : CyclicPolyRing N → M) (sk : HqcSecretKey N σType) (c : HqcCiphertext N) :
    optHqcDecrypt τ dec sk c = hqcDecrypt dec sk c := by
  unfold optHqcDecrypt hqcDecrypt
  rw [adaptiveWordMul_avx2_eq_mul]

/-- **End-to-end OptHQC PKE correctness (`main.tex:279`)**:
for any threshold `τ`, bounded-distance code `(enc, dec)` of radius `δ`, and noise satisfying
`polyWeight (x * r₂ - r₁ * y + e) ≤ δ`, OptHQC KeyGen → Encrypt → Decrypt recovers `m`
bit-for-bit identically to standard HQC. -/
theorem optHqcDecrypt_optHqcEncrypt_eq {N δ : ℕ} [NeZero N] {M σType : Type*} (τ : ℕ)
    (enc : M → CyclicPolyRing N) (dec : CyclicPolyRing N → M)
    (hdec : ∀ (m : M) (err : CyclicPolyRing N), polyWeight err ≤ δ → dec (enc m + err) = m)
    (h x y r₁ r₂ e : CyclicPolyRing N) (σ : σType) (m : M)
    (hnoise : polyWeight (x * r₂ - r₁ * y + e) ≤ δ) :
    let (pk, sk) := optHqcKeyGen τ h x y σ
    optHqcDecrypt τ dec sk (optHqcEncrypt τ enc pk m r₁ r₂ e) = m := by
  dsimp only
  rw [optHqcKeyGen_eq_hqcKeyGen, optHqcEncrypt_eq_hqcEncrypt, optHqcDecrypt_eq_hqcDecrypt]
  exact hqcDecrypt_hqcEncrypt_eq enc dec hdec h x y r₁ r₂ e σ m hnoise

/-- **End-to-end joint non-vacuity witness**: demonstrates on non-word-aligned `N = 7` with the
genuine `[7, 1, 7]` repetition code (`δ = 3`), nonzero secret/randomness weights `ω = 1, ω_r = 1`,
nonzero error weight `ω_e = 1` (`2 * 1 * 1 + 1 = 3 ≤ δ`), and nonzero message `m = 1` that both
the sparse (`τ = 10`) and dense (`τ = 0`) OptHQC scheduler branches recover `m = 1` identically. -/
theorem optHqc_endToEnd_nonvacuity_witness :
    let h : CyclicPolyRing 7 := vecToPoly 7 ![1, 0, 1, 1, 0, 1, 0]
    let x : CyclicPolyRing 7 := vecToPoly 7 ![1, 0, 0, 0, 0, 0, 0]
    let y : CyclicPolyRing 7 := vecToPoly 7 ![0, 1, 0, 0, 0, 0, 0]
    let r₁ : CyclicPolyRing 7 := vecToPoly 7 ![0, 0, 1, 0, 0, 0, 0]
    let r₂ : CyclicPolyRing 7 := vecToPoly 7 ![0, 0, 0, 1, 0, 0, 0]
    let e : CyclicPolyRing 7 := vecToPoly 7 ![0, 0, 0, 0, 1, 0, 0]
    let (pkS, skS) := optHqcKeyGen 10 h x y ()
    let (pkD, skD) := optHqcKeyGen 0 h x y ()
    polyWeight x = 1 ∧ polyWeight y = 1 ∧
    polyWeight r₁ = 1 ∧ polyWeight r₂ = 1 ∧ polyWeight e = 1 ∧
    optHqcDecrypt 10 rep7Decode skS (optHqcEncrypt 10 rep7Encode pkS 1 r₁ r₂ e) = 1 ∧
    optHqcDecrypt 0 rep7Decode skD (optHqcEncrypt 0 rep7Encode pkD 1 r₁ r₂ e) = 1 := by
  intro h x y r₁ r₂ e
  have hx : polyWeight x = 1 := by rw [polyWeight_vecToPoly_fin7]; decide
  have hy : polyWeight y = 1 := by rw [polyWeight_vecToPoly_fin7]; decide
  have hr₁ : polyWeight r₁ = 1 := by rw [polyWeight_vecToPoly_fin7]; decide
  have hr₂ : polyWeight r₂ = 1 := by rw [polyWeight_vecToPoly_fin7]; decide
  have he : polyWeight e = 1 := by rw [polyWeight_vecToPoly_fin7]; decide
  have hnoise : polyWeight (x * r₂ - r₁ * y + e) ≤ 3 :=
    (hqcDecrypt_noise_weight_le_params hx hy hr₁ hr₂ he).trans (by decide)
  refine ⟨hx, hy, hr₁, hr₂, he, ?_, ?_⟩
  · exact optHqcDecrypt_optHqcEncrypt_eq 10 rep7Encode rep7Decode rep7Decode_correct
      h x y r₁ r₂ e () 1 hnoise
  · exact optHqcDecrypt_optHqcEncrypt_eq 0 rep7Encode rep7Decode rep7Decode_correct
      h x y r₁ r₂ e () 1 hnoise

end HqcAlgorithms

end Papers.arxiv_2512_12904
