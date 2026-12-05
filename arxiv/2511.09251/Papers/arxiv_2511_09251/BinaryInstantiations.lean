module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_09251.BaseCodeInstantiation
public import Papers.arxiv_2511_09251.Construction1MDS
public import Papers.arxiv_2511_09251.Construction1Access
public import Papers.arxiv_2511_09251.Construction2MDS
public import Papers.arxiv_2511_09251.Construction2Repair

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Binary Instantiations, Joint Satisfiability, and Errata Counterexamples

Non-degenerate binary (`ZMod 2`) joint-satisfiability witnesses for Generic Constructions 1 and 2
and compiling genuine-carrier binary counterexamples for `README.md#formalization-notes`,
all proved under standard Lean axioms.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

/-! ### 1. Non-Degenerate Binary Array Code Helpers -/

section Helpers

private lemma zmod2_add_self {m : ℕ} (v : Fin m → ZMod 2) : v + v = 0 := by
  ext p; change v p + v p = 0; exact (by decide : ∀ x : ZMod 2, x + x = 0) (v p)

private lemma zmod2_mat_one_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 : Matrix (Fin m) (Fin m) (ZMod 2)) ≠ 0 := fun h ↦ by
  simpa using congrFun (congrFun h ⟨0, hm⟩) ⟨0, hm⟩

private lemma arrayCode_nondegenerate {F : Type*} [Field F] {n l k : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n) (Fin l)}
    (hmds : TauCeti.IsMDSArrayCode C k) (hk : 1 ≤ k) (hl : 0 < l) (hkn : k < n) :
    C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank F C = k * l ∧ 0 < Module.finrank F C := by
  have hfin : Module.finrank F C = k * l := by simpa [Fintype.card_fin] using hmds.finrank_eq
  have hpos : 0 < Module.finrank F C := hfin ▸ Nat.mul_pos hk hl
  refine ⟨fun hbot ↦ by rw [hbot, finrank_bot] at hpos; omega, fun htop ↦ ?_, hfin, hpos⟩
  rw [htop, finrank_top, Module.finrank_pi_fintype] at hfin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_const,
    Finset.card_fin, smul_eq_mul] at hfin
  nlinarith

end Helpers

/-! ### 2. Binary Joint-Satisfiability Theorems for Generic Constructions 1 and 2 -/

section BinaryInstantiations

/-- For every admissible parameter tuple, instantiating Generic Construction 1 over `ZMod 2` with
`binaryVandermondeBase` and `Ψ₁ = Ψ₂ = Ψ₃ = 1`, `Ψ₄ = binaryPsi4` yields a non-degenerate binary
array code satisfying both the MDS property and optimal access bandwidth with `k + s - 1`
helpers. -/
theorem binary_code1_instantiation_general {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hrk : r < k) (hkK : k ≤ K)
    (hm : 2 ≤ m) (hKr : K + r ≤ 2 ^ m) :
    let A := binaryVandermondeBase K r m (by omega) hKr
    let Ψ₄ := binaryPsi4 m hm
    let C := code1 K k r s m A 1 1 1 Ψ₄
    C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 2) C = k * code1Subpacket k r s m ∧
      0 < Module.finrank (ZMod 2) C ∧ TauCeti.IsMDSArrayCode C k ∧
      HasOptimalAccessBandwidth C k (k + s - 1) := by
  dsimp only
  have hl : 0 < code1Subpacket k r s m := by
    rw [code1Subpacket_def]; exact Nat.mul_pos (by omega) (code1GridLen_pos k r hs)
  have hA := binaryVandermondeBase_isMDSArrayCode K r m (by omega) hKr
  have h1 := zmod2_one_rank m
  have h4 := binaryPsi4_rank m hm
  have hpair := psiPairMatrix_binaryPsi4_rank m hm
  have hmds := code1_isMDSArrayCode hs hkK hA h1 h1 hpair
  have hopt := code1_hasOptimalAccessBandwidth hs hsr (by omega) hkK hA h1 h1 h1 h4 hpair
  obtain ⟨hb, ht, hf, hp⟩ := arrayCode_nondegenerate hmds (by omega) hl (by omega : k < k + r)
  exact ⟨hb, ht, hf, hp, hmds, hopt⟩

/-- Strict concrete binary witnesses for Generic Construction 1 at two parameter tuples
(`l = 48` and `l = 24`, the latter also MSR), simultaneously satisfying all standing hypotheses
over `ZMod 2`. -/
theorem exists_binary_code1_strict :
    (∃ (A : Fin 3 → Fin 8 → Matrix (Fin 3) (Fin 3) (ZMod 2))
        (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      let C := code1 5 4 3 2 3 A Ψ₁ Ψ₂ Ψ₃ Ψ₄
      TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 5 ∧
        Ψ₁.rank = 3 ∧ Ψ₂.rank = 3 ∧ Ψ₃.rank = 3 ∧ Ψ₄.rank = 3 ∧
        (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 6 ∧ code1Subpacket 4 3 2 3 = 48 ∧
        C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 2) C = 4 * 48 ∧
        0 < Module.finrank (ZMod 2) C ∧ TauCeti.IsMDSArrayCode C 4 ∧
        HasOptimalAccessBandwidth C 4 5) ∧
    (∃ (A : Fin 2 → Fin 5 → Matrix (Fin 3) (Fin 3) (ZMod 2))
        (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      let C := code1 3 3 2 2 3 A Ψ₁ Ψ₂ Ψ₃ Ψ₄
      TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3 ∧
        Ψ₁.rank = 3 ∧ Ψ₂.rank = 3 ∧ Ψ₃.rank = 3 ∧ Ψ₄.rank = 3 ∧
        (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 6 ∧ code1Subpacket 3 2 2 3 = 24 ∧
        C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 2) C = 3 * 24 ∧
        0 < Module.finrank (ZMod 2) C ∧ TauCeti.IsMDSArrayCode C 3 ∧
        HasOptimalAccessBandwidth C 3 4 ∧ TauCeti.IsMSRCode C 3 4) := by
  have hm : (2 : ℕ) ≤ 3 := by decide
  constructor
  · have hKr : 5 + 3 ≤ 2 ^ 3 := by decide
    obtain ⟨hb, ht, hf, hp, hmds, hopt⟩ := binary_code1_instantiation_general (K := 5) (k := 4)
      (r := 3) (s := 2) (m := 3) (by decide) (by decide) (by decide) (by decide) hm hKr
    exact ⟨binaryVandermondeBase 5 3 3 (by decide) hKr, 1, 1, 1, binaryPsi4 3 hm,
      binaryVandermondeBase_isMDSArrayCode 5 3 3 (by decide) hKr, zmod2_one_rank 3,
      zmod2_one_rank 3, zmod2_one_rank 3, binaryPsi4_rank 3 hm,
      psiPairMatrix_binaryPsi4_rank 3 hm, by decide, hb, ht, hf, hp, hmds, hopt⟩
  · have hKr : 3 + 2 ≤ 2 ^ 3 := by decide
    obtain ⟨hb, ht, hf, hp, hmds, hopt⟩ := binary_code1_instantiation_general (K := 3) (k := 3)
      (r := 2) (s := 2) (m := 3) (by decide) (by decide) (by decide) (by decide) hm hKr
    exact ⟨binaryVandermondeBase 3 2 3 (by decide) hKr, 1, 1, 1, binaryPsi4 3 hm,
      binaryVandermondeBase_isMDSArrayCode 3 2 3 (by decide) hKr, zmod2_one_rank 3,
      zmod2_one_rank 3, zmod2_one_rank 3, binaryPsi4_rank 3 hm,
      psiPairMatrix_binaryPsi4_rank 3 hm, by decide, hb, ht, hf, hp, hmds, hopt,
      hopt.isMSRCode_of_full_helpers hmds (by decide)⟩

/-- For every admissible parameter tuple, instantiating Generic Construction 2 over `ZMod 2` with
`binaryVandermondeBase` and `Ψ₁ = Ψ₂ = Ψ₃ = 1`, `Ψ₄ = binaryPsi4` yields a non-degenerate binary
array code satisfying the MDS property, optimal repair bandwidth across all nodes, optimal access
bandwidth on `s * (k + r) / (s + 1)` nodes, and strictly sub-factor-two average access count. -/
theorem binary_code2_instantiation_general {K k r s m : ℕ}
    (hs : 2 ≤ s) (hr : r = 2 * s) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hkK : k ≤ (s + 1) * (K + r) / r - r) (hm : 2 ≤ m) (hKr : K + r ≤ 2 ^ m) :
    let A := binaryVandermondeBase K r m (by omega) hKr
    let Ψ₄ := binaryPsi4 m hm
    let C := code2 K k r s m A 1 1 1 Ψ₄
    C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 2) C = k * code2Subpacket k r s m ∧
      0 < Module.finrank (ZMod 2) C ∧ TauCeti.IsMDSArrayCode C k ∧
      HasOptimalRepairBandwidth C k (k + s - 1) ∧
      (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) < s).card =
        s * (k + r) / (s + 1) ∧
      (∀ j : Fin (k + r), j.1 % (s + 1) < s → IsOptimalAccessNode C k (k + s - 1) j) ∧
      (∃ S : Finset (Fin (k + r)), S.card = s * (k + r) / (s + 1) ∧
        ∀ j ∈ S, IsOptimalAccessNode C k (k + s - 1) j) ∧
      ((∑ j : Fin (k + r), (code2NodeAccessCount (ZMod 2) (by omega) (by omega) hdvd m j : ℚ)) /
        ((k + r : ℕ) : ℚ)) = (2 * (s : ℚ)) / ((s : ℚ) + 1) * code2OptimalBandwidth k r s m ∧
      ((∑ j : Fin (k + r), (code2NodeAccessCount (ZMod 2) (by omega) (by omega) hdvd m j : ℚ)) /
        ((k + r : ℕ) : ℚ)) < 2 * code2OptimalBandwidth k r s m := by
  dsimp only
  have hl : 0 < code2Subpacket k r s m := by
    rw [code2Subpacket_def]; exact Nat.mul_pos (by omega) (code2GridLen_pos k r (by omega))
  have hA := binaryVandermondeBase_isMDSArrayCode K r m (by omega) hKr
  have h1 := zmod2_one_rank m
  have h4 := binaryPsi4_rank m hm
  have hpair := psiPairMatrix_binaryPsi4_rank m hm
  have hmds := code2_isMDSArrayCode_even hs hr hk hdvd hkK hA h1 h1 h1 h4 hpair
  obtain ⟨hrep, hacc⟩ := code2_hasOptimalRepairBandwidth hs hr hk hdvd hkK hA h1 h1 h1 h4 hpair
  have hcard : (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) < s).card =
      s * (k + r) / (s + 1) :=
    (Nat.div_eq_of_eq_mul_left (Nat.succ_pos s) (card_filter_mod_lt_mul_code2 hdvd).symm).symm
  obtain ⟨havg_eq, havg_lt⟩ := code2_average_accessed_symbols (ZMod 2) (by omega) hr hdvd (m := m)
  obtain ⟨hb, ht, hf, hp⟩ := arrayCode_nondegenerate hmds hk hl (by omega : k < k + r)
  exact ⟨hb, ht, hf, hp, hmds, hrep, hcard, hacc,
    ⟨Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) < s, hcard,
      fun j hj ↦ hacc j (Finset.mem_filter.mp hj).2⟩, havg_eq, havg_lt hk (by omega)⟩

/-- Strict concrete binary witness for Generic Construction 2 over `ZMod 2`, simultaneously
satisfying all standing hypotheses together with MDS, optimal repair, optimal access on six
nodes, and sub-factor-two average access count. -/
theorem exists_binary_code2_strict :
    ∃ (A : Fin 4 → Fin 12 → Matrix (Fin 4) (Fin 4) (ZMod 2))
        (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      let C := code2 8 5 4 2 4 A Ψ₁ Ψ₂ Ψ₃ Ψ₄
      TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 8 ∧
        Ψ₁.rank = 4 ∧ Ψ₂.rank = 4 ∧ Ψ₃.rank = 4 ∧ Ψ₄.rank = 4 ∧
        (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 8 ∧ code2Subpacket 5 4 2 4 = 32 ∧
        C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 2) C = 5 * 32 ∧
        0 < Module.finrank (ZMod 2) C ∧ TauCeti.IsMDSArrayCode C 5 ∧
        HasOptimalRepairBandwidth C 5 6 ∧
        (∃ S : Finset (Fin 9), S.card = 6 ∧ ∀ j ∈ S, IsOptimalAccessNode C 5 6 j) ∧
        ((∑ j : Fin 9, (code2NodeAccessCount (ZMod 2) (by decide) (by decide)
            (by decide : 3 ∣ 5 + 4) 4 j : ℚ)) / (9 : ℚ)) =
          (4 / 3 : ℚ) * code2OptimalBandwidth 5 4 2 4 ∧
        ((∑ j : Fin 9, (code2NodeAccessCount (ZMod 2) (by decide) (by decide)
            (by decide : 3 ∣ 5 + 4) 4 j : ℚ)) / (9 : ℚ)) <
          2 * code2OptimalBandwidth 5 4 2 4 := by
  have hm : (2 : ℕ) ≤ 4 := by decide
  have hKr : 8 + 4 ≤ 2 ^ 4 := by decide
  obtain ⟨hb, ht, hf, hp, hmds, hrep, -, -, hS, havg_eq, havg_lt⟩ :=
    binary_code2_instantiation_general (K := 8) (k := 5) (r := 4) (s := 2) (m := 4)
      (by decide) rfl (by decide) (by decide) (by decide) hm hKr
  have hS' : ∃ S : Finset (Fin 9), S.card = 6 ∧ ∀ j ∈ S, IsOptimalAccessNode (code2 8 5 4 2 4
      (binaryVandermondeBase 8 4 4 (by decide) hKr) 1 1 1 (binaryPsi4 4 hm)) 5 6 j := by
    simpa using hS
  have hrat : (2 * ((2 : ℕ) : ℚ)) / (((2 : ℕ) : ℚ) + 1) = (4 / 3 : ℚ) := by norm_num
  have hcast : ((5 + 4 : ℕ) : ℚ) = (9 : ℚ) := by norm_num
  rw [hrat, hcast] at havg_eq; rw [hcast] at havg_lt
  exact ⟨binaryVandermondeBase 8 4 4 (by decide) hKr, 1, 1, 1, binaryPsi4 4 hm,
    binaryVandermondeBase_isMDSArrayCode 8 4 4 (by decide) hKr, zmod2_one_rank 4,
    zmod2_one_rank 4, zmod2_one_rank 4, binaryPsi4_rank 4 hm,
    psiPairMatrix_binaryPsi4_rank 4 hm, by decide, hb, ht, hf, hp, hmds, hrep, hS',
    havg_eq, havg_lt⟩

end BinaryInstantiations

/-! ### 3. Compiling Genuine-Carrier `ZMod 2` Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Literal matrix-membership block-column index set consisting of all `j` such that the `a`-th
block-row slice contains a nonzero block column belonging to
`{L_j, L_j * Ψ₁, L_j * Ψ₂, L_j * Ψ₃, L_j * Ψ₄}` where `L_j` is reduced modulo `k + r`. -/
def literalMatrixColSet {F : Type*} [Field F] [DecidableEq F] (K k r s m : ℕ) (hkK : k ≤ K)
    (hkr : 0 < k + r) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) : Finset (Fin (((k + r) / s + 1) * s)) :=
  Finset.univ.filter fun j ↦ ∃ col,
    (∃ i, code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col ≠ 0) ∧
    ∃ Ψ ∈ ({1, Ψ₁, Ψ₂, Ψ₃, Ψ₄} : Finset (Matrix (Fin m) (Fin m) F)), ∀ i,
      code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col =
        code1BaseColVec K k r m hkr hkK A j.1 i * Ψ

/-- Defining formula for `literalMatrixColSet`. -/
theorem literalMatrixColSet_def {F : Type*} [Field F] [DecidableEq F] (K k r s m : ℕ)
    (hkK : k ≤ K) (hkr : 0 < k + r) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) :
    literalMatrixColSet K k r s m hkK hkr A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a =
      Finset.univ.filter fun j ↦ ∃ col,
        (∃ i, code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col ≠ 0) ∧
        ∃ Ψ ∈ ({1, Ψ₁, Ψ₂, Ψ₃, Ψ₄} : Finset (Matrix (Fin m) (Fin m) F)), ∀ i,
          code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col =
            code1BaseColVec K k r m hkr hkK A j.1 i * Ψ := by rfl

/-- Membership characterization for `literalMatrixColSet`. -/
@[simp, grind =]
theorem mem_literalMatrixColSet {F : Type*} [Field F] [DecidableEq F] {K k r s m : ℕ}
    {hkK : k ≤ K} {hkr : 0 < k + r} {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} {cols : Fin r → Fin (k + r)}
    {a : Fin (code1GridLen k r s)} {j : Fin (((k + r) / s + 1) * s)} :
    j ∈ literalMatrixColSet K k r s m hkK hkr A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a ↔ ∃ col,
      (∃ i, code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col ≠ 0) ∧
      ∃ Ψ ∈ ({1, Ψ₁, Ψ₂, Ψ₃, Ψ₄} : Finset (Matrix (Fin m) (Fin m) F)), ∀ i,
        code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col =
          code1BaseColVec K k r m hkr hkK A j.1 i * Ψ := by simp [literalMatrixColSet_def]

/-- Literal matrix-membership block-column fiber collecting all nonzero block columns of slice
`a` belonging to `{L_j, L_j * Ψ₁, L_j * Ψ₂, L_j * Ψ₃, L_j * Ψ₄}` where `L_j` is reduced
modulo `k + r`. -/
def literalMatrixColFiber {F : Type*} [Field F] [DecidableEq F] (K k r s m : ℕ) (hkK : k ≤ K)
    (hkr : 0 < k + r) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (j : Fin (((k + r) / s + 1) * s)) :
    Finset (Fin (r * code1GridLen k r s)) :=
  Finset.univ.filter fun col ↦
    (∃ i, code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col ≠ 0) ∧
    ∃ Ψ ∈ ({1, Ψ₁, Ψ₂, Ψ₃, Ψ₄} : Finset (Matrix (Fin m) (Fin m) F)), ∀ i,
      code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col =
        code1BaseColVec K k r m hkr hkK A j.1 i * Ψ

/-- Defining formula for `literalMatrixColFiber`. -/
theorem literalMatrixColFiber_def {F : Type*} [Field F] [DecidableEq F] (K k r s m : ℕ)
    (hkK : k ≤ K) (hkr : 0 < k + r) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (a : Fin (code1GridLen k r s)) (j : Fin (((k + r) / s + 1) * s)) :
    literalMatrixColFiber K k r s m hkK hkr A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a j =
      Finset.univ.filter fun col ↦
        (∃ i, code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col ≠ 0) ∧
        ∃ Ψ ∈ ({1, Ψ₁, Ψ₂, Ψ₃, Ψ₄} : Finset (Matrix (Fin m) (Fin m) F)), ∀ i,
          code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col =
            code1BaseColVec K k r m hkr hkK A j.1 i * Ψ := by rfl

/-- Membership characterization for `literalMatrixColFiber`. -/
@[simp, grind =]
theorem mem_literalMatrixColFiber {F : Type*} [Field F] [DecidableEq F] {K k r s m : ℕ}
    {hkK : k ≤ K} {hkr : 0 < k + r} {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} {cols : Fin r → Fin (k + r)}
    {a : Fin (code1GridLen k r s)} {j : Fin (((k + r) / s + 1) * s)}
    {col : Fin (r * code1GridLen k r s)} :
    col ∈ literalMatrixColFiber K k r s m hkK hkr A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a j ↔
      (∃ i, code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col ≠ 0) ∧
      ∃ Ψ ∈ ({1, Ψ₁, Ψ₂, Ψ₃, Ψ₄} : Finset (Matrix (Fin m) (Fin m) F)), ∀ i,
        code1SubmatrixBlockRow K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a i col =
          code1BaseColVec K k r m hkr hkK A j.1 i * Ψ := by simp [literalMatrixColFiber_def]

/-- Counterexample over `ZMod 2` satisfying all standing assumptions of Generic Construction 1:
under the literal reduced matrix-membership definition, every slice `a` contains `0`, `1`, and
`5`, so `3 ≤ card` for all `a`, the minimum over `a` is not `2`, and the fibers at `0` and `5`
are equal and nonempty (hence not disjoint). -/
theorem counterexample_literal_matrix_colSet :
    let A := binaryVandermondeBase 3 2 3 (by decide) (by decide)
    let Ψ₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
    let Ψ₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
    let Ψ₃ : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
    let Ψ₄ := binaryPsi4 3 (by decide)
    let cols : Fin 2 → Fin 5 := ![0, 1]
    TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3 ∧
      Ψ₁.rank = 3 ∧ Ψ₂.rank = 3 ∧ Ψ₃.rank = 3 ∧ Ψ₄.rank = 3 ∧
      (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 6 ∧ StrictMono cols ∧
      (∀ a : Fin 8,
        (0 : Fin 6) ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄
          cols a ∧
        (1 : Fin 6) ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄
          cols a ∧
        (5 : Fin 6) ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄
          cols a ∧
        3 ≤ (literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄
          cols a).card) ∧
      (Finset.univ.inf' Finset.univ_nonempty fun a : Fin 8 ↦
        (literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄
          cols a).card) ≠ 2 ∧
      (∀ a : Fin 8,
        literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a 0 =
          literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a 5 ∧
        (literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄
          cols a 0).Nonempty ∧
        ¬ Disjoint
          (literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a 0)
          (literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A Ψ₁ Ψ₂ Ψ₃ Ψ₄
            cols a 5)) := by
  dsimp only
  let A := binaryVandermondeBase 3 2 3 (by decide) (by decide)
  let Ψ₄ := binaryPsi4 3 (by decide)
  let cols : Fin 2 → Fin 5 := ![0, 1]
  have h1 := zmod2_one_rank 3
  have hone_ne := zmod2_mat_one_ne_zero (m := 3) (by decide)
  have hbase05 : ∀ i : Fin 2, code1BaseColVec 3 3 2 3 (by decide) (le_refl 3) A 5 i =
      code1BaseColVec 3 3 2 3 (by decide) (le_refl 3) A 0 i := fun i ↦ by
    rw [code1BaseColVec_def, code1BaseColVec_def]
  have hrow0 : ∀ (a : Fin 8) (i : Fin 2),
      code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols a i (finProdFinEquiv (0, a)) =
        code1BaseColVec 3 3 2 3 (by decide) (le_refl 3) A 0 i * 1 := fun a i ↦ by
    let a' : Fin (code1GridLen 3 2 2) := a
    change code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols a' i (finProdFinEquiv (0, a')) = _
    rw [code1SubmatrixBlockRow_eq, code1BaseColVec_def, mul_one]
    have hu0 : (cols 0).1 % 2 = 0 := rfl
    rcases Nat.eq_zero_or_pos (sDigit 2 a'.1 ((cols 0).1 / 2)) with ha0 | ha_pos
    · exact code1BlockEntry_diag_eq (le_refl 3) A 1 1 1 Ψ₄ i (cols 0) a' (ha0.trans hu0.symm)
    · exact (code1BlockEntry_diag_gt (le_refl 3) A 1 1 1 Ψ₄ i (cols 0) a'
        (by omega)).trans (mul_one _)
  have hrow0_ne : ∀ a : Fin 8, code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols a 0
      (finProdFinEquiv (0, a)) ≠ 0 := fun a ↦ by
    rw [hrow0 a 0, code1BaseColVec_def, mul_one]
    change binaryVandermondeBase 3 2 3 (by decide) (by decide) (0 : Fin 2) 0 ≠ 0
    rw [binaryVandermondeBase_zero_row (by decide) (by decide) rfl 0]; exact hone_ne
  have hrow1 : ∀ (a : Fin 8) (i : Fin 2),
      code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols a i (finProdFinEquiv (1, a)) =
        code1BaseColVec 3 3 2 3 (by decide) (le_refl 3) A 1 i * 1 := fun a i ↦ by
    let a' : Fin (code1GridLen 3 2 2) := a
    change code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols a' i (finProdFinEquiv (1, a')) = _
    rw [code1SubmatrixBlockRow_eq, code1BaseColVec_def, mul_one]
    have hdig_lt : sDigit 2 a'.1 ((cols 1).1 / 2) < 2 := sDigit_lt (by decide)
    have hu1 : (cols 1).1 % 2 = 1 := rfl
    rcases lt_trichotomy (sDigit 2 a'.1 ((cols 1).1 / 2)) 1 with hlt | heq | hgt
    · exact (code1BlockEntry_diag_lt (le_refl 3) A 1 1 1 Ψ₄ i (cols 1) a'
        (by omega)).trans (mul_one _)
    · exact code1BlockEntry_diag_eq (le_refl 3) A 1 1 1 Ψ₄ i (cols 1) a' (heq.trans hu1.symm)
    · omega
  have hrow1_ne : ∀ a : Fin 8, code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols a 0
      (finProdFinEquiv (1, a)) ≠ 0 := fun a ↦ by
    rw [hrow1 a 0, code1BaseColVec_def, mul_one]
    change binaryVandermondeBase 3 2 3 (by decide) (by decide) (0 : Fin 2) 1 ≠ 0
    rw [binaryVandermondeBase_zero_row (by decide) (by decide) rfl 1]; exact hone_ne
  have hsets : ∀ a : Fin 8,
      (0 : Fin 6) ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a ∧
      (1 : Fin 6) ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a ∧
      (5 : Fin 6) ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a ∧
      3 ≤ (literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄
        cols a).card := fun a ↦ by
    have hmem : ∀ j ∈ ({0, 1, 5} : Finset (Fin 6)),
        j ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a := by
      intro j hj; let a' : Fin (code1GridLen 3 2 2) := a
      change j ∈ literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a'
      rw [mem_literalMatrixColSet]
      rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 5) with rfl | rfl | rfl
      · exact ⟨finProdFinEquiv (0, a'), ⟨0, hrow0_ne a⟩, 1, by simp, hrow0 a⟩
      · exact ⟨finProdFinEquiv (1, a'), ⟨0, hrow1_ne a⟩, 1, by simp, hrow1 a⟩
      · exact ⟨finProdFinEquiv (0, a'), ⟨0, hrow0_ne a⟩, 1, by simp,
          fun i ↦ (hrow0 a i).trans (congrArg (· * 1) (hbase05 i).symm)⟩
    exact ⟨hmem 0 (by decide), hmem 1 (by decide), hmem 5 (by decide),
      (by decide : ({0, 1, 5} : Finset (Fin 6)).card = 3).symm.trans_le
        (Finset.card_le_card hmem)⟩
  have hinf_ne : (Finset.univ.inf' Finset.univ_nonempty fun a : Fin 8 ↦
      (literalMatrixColSet 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a).card) ≠ 2 := by
    have hge3 := Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ (hsets a).2.2.2; omega
  have hfib : ∀ a : Fin 8,
      literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a 0 =
        literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a 5 ∧
      (literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄
        cols a 0).Nonempty ∧
      ¬ Disjoint
        (literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a 0)
        (literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a 5) :=
    fun a ↦ by
      let a' : Fin (code1GridLen 3 2 2) := a
      have heq : literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a 0 =
          literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a 5 := by
        ext col
        change (col ∈ literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide)
            A 1 1 1 Ψ₄ cols a' 0) ↔
          (col ∈ literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄ cols a' 5)
        simp only [mem_literalMatrixColFiber, Fin.val_zero, show (5 : Fin 6).1 = 5 from rfl,
          hbase05]
      have hne : (literalMatrixColFiber 3 3 2 2 3 (le_refl 3) (by decide) A 1 1 1 Ψ₄
          cols a 0).Nonempty := ⟨finProdFinEquiv (0, a'),
        mem_literalMatrixColFiber.mpr ⟨⟨0, hrow0_ne a⟩, 1, by simp, hrow0 a⟩⟩
      refine ⟨heq, hne, fun hd ↦ ?_⟩
      rw [← heq] at hd; obtain ⟨c, hc⟩ := hne; exact Finset.disjoint_left.mp hd hc hc
  exact ⟨binaryVandermondeBase_isMDSArrayCode 3 2 3 (by decide) (by decide), h1, h1, h1,
    binaryPsi4_rank 3 (by decide), psiPairMatrix_binaryPsi4_rank 3 (by decide), by decide, hsets,
    hinf_ne, hfib⟩

/-- Counterexample over `ZMod 2` satisfying all standing assumptions of Generic Construction 1:
the single-row kernel equation at `a = 0` admits a vector `x` whose `(1, 0)`-block component is
nonzero even though `(1, 0) ∈ code1ActiveCols`. -/
theorem counterexample_singleRow_kernel_activeCols :
    let A := binaryVandermondeBase 3 2 3 (by decide) (by decide)
    let Ψ₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
    let Ψ₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
    let Ψ₃ : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1
    let Ψ₄ := binaryPsi4 3 (by decide)
    let cols : Fin 2 → Fin 5 := ![0, 1]
    TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3 ∧
      Ψ₁.rank = 3 ∧ Ψ₂.rank = 3 ∧ Ψ₃.rank = 3 ∧ Ψ₄.rank = 3 ∧
      (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 6 ∧ StrictMono cols ∧
      ∃ x : Fin 2 → Fin 8 → Fin 3 → ZMod 2,
        (∀ i : Fin 2, ∑ h : Fin 2, ∑ b : Fin 8,
          code1BlockEntry 3 3 2 2 3 A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) (0 : Fin 8) b *ᵥ x h b = 0) ∧
        (∀ i : Fin 2, ∑ col : Fin (2 * 8),
          code1SubmatrixBlockRow 3 3 2 2 3 A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols (0 : Fin 8) i col *ᵥ
            x (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2 = 0) ∧
        ((1, (0 : Fin 8)) ∈ code1ActiveCols 3 2 2 (by decide) cols (0 : Fin 8) ∧
          x 1 0 ≠ 0) := by
  dsimp only
  let A := binaryVandermondeBase 3 2 3 (by decide) (by decide)
  let Ψ₄ := binaryPsi4 3 (by decide); let cols : Fin 2 → Fin 5 := ![0, 1]
  have h1 := zmod2_one_rank 3; have h4 := binaryPsi4_rank 3 (by decide)
  let v : Fin 3 → ZMod 2 := Pi.single 0 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have h0 := congrFun hv0 0; simp [v] at h0
  let x : Fin 2 → Fin 8 → Fin 3 → ZMod 2 := fun h b ↦
    if h = 0 then (if b = 1 then v else 0) else (if b = 0 then Ψ₄ *ᵥ v else 0)
  let a0 : Fin (code1GridLen 3 2 2) := (0 : Fin 8)
  have hx_sum : ∀ i : Fin 2, ∑ h : Fin 2, ∑ b : Fin 8,
      code1BlockEntry 3 3 2 2 3 A 1 1 1 Ψ₄ i (cols h) (0 : Fin 8) b *ᵥ x h b = 0 := fun i ↦ by
    rw [Fin.sum_univ_two]
    have h0_sum : (∑ b : Fin 8, code1BlockEntry 3 3 2 2 3 A 1 1 1 Ψ₄ i (cols 0) a0 b *ᵥ
        x 0 b) = (A i 1 * Ψ₄) *ᵥ v := by
      have ha0 : sDigit 2 a0.1 ((cols 0).1 / 2) = (cols 0).1 % 2 := by decide
      let d0 : Fin (code1Exponent 3 2 2) :=
        ⟨(cols 0).1 / 2, div_lt_code1Exponent (by decide) (cols 0).2⟩
      have h0eq : (finReplaceDigit (a0 : Fin (2 ^ code1Exponent 3 2 2)) d0 0 : Fin 8) = 0 := by
        ext; decide
      have h1eq : (finReplaceDigit (a0 : Fin (2 ^ code1Exponent 3 2 2)) d0 1 : Fin 8) = 1 := by
        ext; decide
      have ht0 : code1BlockEntry 3 3 2 2 3 A 1 1 1 Ψ₄ i (cols 0) a0
          (finReplaceDigit (a0 : Fin (2 ^ code1Exponent 3 2 2)) d0 0) *ᵥ
          x 0 (finReplaceDigit (a0 : Fin (2 ^ code1Exponent 3 2 2)) d0 0) = 0 := by
        rw [(by rw [h0eq]; rfl :
          x 0 (finReplaceDigit (a0 : Fin (2 ^ code1Exponent 3 2 2)) d0 0) = 0)]
        exact Matrix.mulVec_zero _
      have ht1 : code1BlockEntry 3 3 2 2 3 A 1 1 1 Ψ₄ i (cols 0) a0
          (finReplaceDigit (a0 : Fin (2 ^ code1Exponent 3 2 2)) d0 1) *ᵥ
          x 0 (finReplaceDigit (a0 : Fin (2 ^ code1Exponent 3 2 2)) d0 1) = (A i 1 * Ψ₄) *ᵥ v :=
        congrArg₂ (· *ᵥ ·) (code1BlockEntry_replace_gt_last (by decide) (le_refl 3) A 1 1 1 Ψ₄ i
          (cols 0) a0 ha0 1 (by decide)) (by rw [h1eq]; rfl)
      change (∑ b : Fin (code1GridLen 3 2 2),
          code1BlockEntry 3 3 2 2 3 A 1 1 1 Ψ₄ i (cols 0) a0 b *ᵥ x 0 b) = _
      rw [code1BlockEntry_row_sum (by decide) A 1 1 1 Ψ₄ i (cols 0) a0, ite_eq_left ha0,
        Fin.sum_univ_two]
      exact (congrArg₂ (· + ·) ht0 ht1).trans (zero_add _)
    have h1_sum : (∑ b : Fin 8, code1BlockEntry 3 3 2 2 3 A 1 1 1 Ψ₄ i (cols 1) a0 b *ᵥ
        x 1 b) = (A i 1 * Ψ₄) *ᵥ v := by
      have ha1 : sDigit 2 a0.1 ((cols 1).1 / 2) ≠ (cols 1).1 % 2 := by decide
      change (∑ b : Fin (code1GridLen 3 2 2),
          code1BlockEntry 3 3 2 2 3 A 1 1 1 Ψ₄ i (cols 1) a0 b *ᵥ x 1 b) = _
      rw [code1BlockEntry_row_sum (by decide) A 1 1 1 Ψ₄ i (cols 1) a0, ite_eq_right ha1,
        code1BlockEntry_diag_lt (le_refl 3) A 1 1 1 Ψ₄ i (cols 1) a0 (by decide), mul_one]
      change A i 1 *ᵥ (Ψ₄ *ᵥ v) = (A i 1 * Ψ₄) *ᵥ v; exact Matrix.mulVec_mulVec v (A i 1) Ψ₄
    rw [h0_sum, h1_sum]; exact zmod2_add_self ((A i 1 * Ψ₄) *ᵥ v)
  have hx_row : ∀ i : Fin 2, ∑ col : Fin (2 * 8),
      code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols (0 : Fin 8) i col *ᵥ
        x (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2 = 0 := fun i ↦ by
    change ∑ col : Fin (2 * code1GridLen 3 2 2),
        code1SubmatrixBlockRow 3 3 2 2 3 A 1 1 1 Ψ₄ cols a0 i col *ᵥ
          x (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2 = 0
    rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_).trans (hx_sum i)
    rw [code1SubmatrixBlockRow_eq, finProdFinEquiv.symm_apply_apply]
  have hx10 : x 1 0 ≠ 0 := fun hz ↦
    hv_ne (mulVec_eq_zero_of_rank_eq (by rw [Fintype.card_fin]; exact h4)
      (by change Ψ₄ *ᵥ v = 0 at hz; exact hz))
  exact ⟨binaryVandermondeBase_isMDSArrayCode 3 2 3 (by decide) (by decide), h1, h1, h1, h4,
    psiPairMatrix_binaryPsi4_rank 3 (by decide), by decide, x, hx_sum, hx_row,
    mem_code1ActiveCols_diag (by decide) cols a0 1, hx10⟩

/-- Literal outer sum over groups `v' ≠ v` in the printed summed block-row expression using the
shifted exponent `w * s ^ (v - 1)` and omitting the final-node summand in groups `v' ≠ v`. -/
def literalAppendixEOtherSum {F : Type*} [Field F] (K k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (i : Fin r) : Fin m → F :=
  let l' := code2GridLen k r s; let hl' : 0 < l' := code2GridLen_pos k r hs
  ∑ v' ∈ Finset.univ.erase v, ((∑ u' : Fin s, if u'.1 < sDigit s a.1 v'.1 then
      A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ (Ψ₃ *ᵥ ∑ w : Fin s, chunk m l'
        (c (code2NodeOfGroupMod hdvd v' (⟨sDigit s a.1 v'.1, sDigit_lt hs⟩ : Fin s).castSucc))
        ⟨((finReplaceDigit a v' u').1 + w.1 * s ^ (v.1 - 1)) % l', Nat.mod_lt _ hl'⟩) else 0) +
    (∑ u' : Fin s, A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
      ((if sDigit s a.1 v'.1 < u'.1 then Ψ₁ else if sDigit s a.1 v'.1 = u'.1 then 1 else Ψ₂) *ᵥ
        ∑ w : Fin s, chunk m l' (c (code2NodeOfGroupMod hdvd v' u'.castSucc))
          ⟨(a.1 + w.1 * s ^ (v.1 - 1)) % l', Nat.mod_lt _ hl'⟩)) +
    (∑ u' : Fin s, if sDigit s a.1 v'.1 < u'.1 then
      A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ (Ψ₄ *ᵥ ∑ w : Fin s, chunk m l'
        (c (code2NodeOfGroupMod hdvd v' (⟨sDigit s a.1 v'.1, sDigit_lt hs⟩ : Fin s).castSucc))
        ⟨((finReplaceDigit a v' u').1 + w.1 * s ^ (v.1 - 1)) % l', Nat.mod_lt _ hl'⟩) else 0))

/-- Defining formula for `literalAppendixEOtherSum`. -/
theorem literalAppendixEOtherSum_def {F : Type*} [Field F] (K k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (i : Fin r) :
    literalAppendixEOtherSum K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i =
      let l' := code2GridLen k r s; let hl' : 0 < l' := code2GridLen_pos k r hs
      ∑ v' ∈ Finset.univ.erase v, ((∑ u' : Fin s, if u'.1 < sDigit s a.1 v'.1 then
          A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ (Ψ₃ *ᵥ ∑ w : Fin s,
            chunk m l' (c (code2NodeOfGroupMod hdvd v' (⟨sDigit s a.1 v'.1, sDigit_lt hs⟩ :
              Fin s).castSucc)) ⟨((finReplaceDigit a v' u').1 + w.1 * s ^ (v.1 - 1)) % l',
              Nat.mod_lt _ hl'⟩) else 0) +
        (∑ u' : Fin s, A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ
          ((if sDigit s a.1 v'.1 < u'.1 then Ψ₁ else if sDigit s a.1 v'.1 = u'.1 then 1 else Ψ₂)
            *ᵥ ∑ w : Fin s, chunk m l' (c (code2NodeOfGroupMod hdvd v' u'.castSucc))
              ⟨(a.1 + w.1 * s ^ (v.1 - 1)) % l', Nat.mod_lt _ hl'⟩)) +
        (∑ u' : Fin s, if sDigit s a.1 v'.1 < u'.1 then
          A i ⟨2 * v'.1 * s + u'.1, code2_groupCol_lt hbound v' u'⟩ *ᵥ (Ψ₄ *ᵥ ∑ w : Fin s,
            chunk m l' (c (code2NodeOfGroupMod hdvd v' (⟨sDigit s a.1 v'.1, sDigit_lt hs⟩ :
              Fin s).castSucc)) ⟨((finReplaceDigit a v' u').1 + w.1 * s ^ (v.1 - 1)) % l',
              Nat.mod_lt _ hl'⟩) else 0)) := by rfl

/-- Literal group-`v` vector displaying shorthand chunk subscripts `w`, `u'`, `u' + w`
modulo `l'`. -/
def literalAppendixEGroupVec {F : Type*} [Field F] (k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (u' : Fin s) : Fin m → F :=
  let l' := code2GridLen k r s; let hl' : 0 < l' := code2GridLen_pos k r hs
  Ψ₁ *ᵥ (∑ w : Fin s, if w.1 < u'.1 then chunk m l'
    (c (code2NodeOfGroupMod hdvd v u'.castSucc)) ⟨w.1 % l', Nat.mod_lt _ hl'⟩ else 0) +
  chunk m l' (c (code2NodeOfGroupMod hdvd v u'.castSucc)) ⟨u'.1 % l', Nat.mod_lt _ hl'⟩ +
  Ψ₂ *ᵥ (∑ w : Fin s, if 1 ≤ w.1 ∧ w.1 ≤ s - 1 - u'.1 then chunk m l'
    (c (code2NodeOfGroupMod hdvd v u'.castSucc)) ⟨(u'.1 + w.1) % l', Nat.mod_lt _ hl'⟩ else 0) +
  Ψ₄ *ᵥ (∑ w : Fin s, if hw : 1 ≤ w.1 ∧ w.1 ≤ u'.1 then chunk m l'
    (c (code2NodeOfGroupMod hdvd v ⟨u'.1 - w.1, by omega⟩)) ⟨u'.1 % l', Nat.mod_lt _ hl'⟩
    else 0) +
  Ψ₃ *ᵥ (∑ w : Fin s, if hw : 1 ≤ w.1 ∧ w.1 ≤ s - 1 - u'.1 then chunk m l'
    (c (code2NodeOfGroupMod hdvd v ⟨u'.1 + w.1, by omega⟩)) ⟨u'.1 % l', Nat.mod_lt _ hl'⟩
    else 0)

/-- Defining formula for `literalAppendixEGroupVec`. -/
theorem literalAppendixEGroupVec_def {F : Type*} [Field F] (k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (u' : Fin s) :
    literalAppendixEGroupVec k r s m hs hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v u' =
      let l' := code2GridLen k r s; let hl' : 0 < l' := code2GridLen_pos k r hs
      Ψ₁ *ᵥ (∑ w : Fin s, if w.1 < u'.1 then chunk m l'
        (c (code2NodeOfGroupMod hdvd v u'.castSucc)) ⟨w.1 % l', Nat.mod_lt _ hl'⟩ else 0) +
      chunk m l' (c (code2NodeOfGroupMod hdvd v u'.castSucc)) ⟨u'.1 % l', Nat.mod_lt _ hl'⟩ +
      Ψ₂ *ᵥ (∑ w : Fin s, if 1 ≤ w.1 ∧ w.1 ≤ s - 1 - u'.1 then chunk m l'
        (c (code2NodeOfGroupMod hdvd v u'.castSucc)) ⟨(u'.1 + w.1) % l', Nat.mod_lt _ hl'⟩
        else 0) +
      Ψ₄ *ᵥ (∑ w : Fin s, if hw : 1 ≤ w.1 ∧ w.1 ≤ u'.1 then chunk m l'
        (c (code2NodeOfGroupMod hdvd v ⟨u'.1 - w.1, by omega⟩)) ⟨u'.1 % l', Nat.mod_lt _ hl'⟩
        else 0) +
      Ψ₃ *ᵥ (∑ w : Fin s, if hw : 1 ≤ w.1 ∧ w.1 ≤ s - 1 - u'.1 then chunk m l'
        (c (code2NodeOfGroupMod hdvd v ⟨u'.1 + w.1, by omega⟩)) ⟨u'.1 % l', Nat.mod_lt _ hl'⟩
        else 0) := by rfl

/-- Literal summed block-row expression combining `literalAppendixEOtherSum` with
`literalAppendixEGroupVec` and the group-final `c_{v(s+1)+s, a(v, u')}` terms. -/
def literalAppendixESum {F : Type*} [Field F] (K k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (i : Fin r) : Fin m → F :=
  literalAppendixEOtherSum K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i +
  (∑ u' : Fin s, A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
    literalAppendixEGroupVec k r s m hs hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v u') +
  (∑ u' : Fin s, A i ⟨2 * v.1 * s + s + u'.1, code2_groupLastCol_lt hbound v u'.2⟩ *ᵥ chunk m
    (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v (Fin.last s))) (finReplaceDigit a v u'))

/-- Defining formula for `literalAppendixESum`. -/
theorem literalAppendixESum_def {F : Type*} [Field F] (K k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (i : Fin r) :
    literalAppendixESum K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i =
      literalAppendixEOtherSum K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i +
      (∑ u' : Fin s, A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
        literalAppendixEGroupVec k r s m hs hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v u') +
      (∑ u' : Fin s, A i ⟨2 * v.1 * s + s + u'.1, code2_groupLastCol_lt hbound v u'.2⟩ *ᵥ
        chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v (Fin.last s)))
          (finReplaceDigit a v u')) := by rfl

/-- Variant of `literalAppendixESum` using `code2GroupAggregatedVec` in group `v`, isolating
the `w * s ^ (v - 1)` shift typo and omitted `(s + 1)`-st node summand in groups `v' ≠ v`. -/
def literalAppendixESumAgg {F : Type*} [Field F] (K k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (i : Fin r) : Fin m → F :=
  literalAppendixEOtherSum K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i +
  (∑ u' : Fin s, A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
    code2GroupAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a u') +
  (∑ u' : Fin s, A i ⟨2 * v.1 * s + s + u'.1, code2_groupLastCol_lt hbound v u'.2⟩ *ᵥ chunk m
    (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v (Fin.last s))) (finReplaceDigit a v u'))

/-- Defining formula for `literalAppendixESumAgg`. -/
theorem literalAppendixESumAgg_def {F : Type*} [Field F] (K k r s m : ℕ) (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (v : Fin (code2GroupCount k r s)) (a : Fin (code2GridLen k r s)) (i : Fin r) :
    literalAppendixESumAgg K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i =
      literalAppendixEOtherSum K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i +
      (∑ u' : Fin s, A i ⟨2 * v.1 * s + u'.1, code2_groupCol_lt hbound v u'⟩ *ᵥ
        code2GroupAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a u') +
      (∑ u' : Fin s, A i ⟨2 * v.1 * s + s + u'.1, code2_groupLastCol_lt hbound v u'.2⟩ *ᵥ
        chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v (Fin.last s)))
          (finReplaceDigit a v u')) := by rfl

private lemma literal_other_sum_eq_zero_of_nodes_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F}
    {v : Fin (code2GroupCount k r s)} {a : Fin (code2GridLen k r s)}
    (hc_zero : ∀ v' ∈ Finset.univ.erase v,
      ∀ w : Fin s, c (code2NodeOfGroupMod hdvd v' w.castSucc) = 0) (i : Fin r) :
    literalAppendixEOtherSum K k r s m hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c v a i = 0 := by
  rw [literalAppendixEOtherSum_def]
  refine Finset.sum_eq_zero fun v' hv' ↦ ?_
  have hzero_chunk : ∀ (w : Fin s) (b : Fin (code2GridLen k r s)),
      chunk m (code2GridLen k r s) (c (code2NodeOfGroupMod hdvd v' w.castSucc)) b = 0 := by
    intro w b; rw [hc_zero v' hv' w]; ext p
    change chunk m (code2GridLen k r s) (0 : Fin (m * code2GridLen k r s) → F) b p = 0
    rw [chunk_apply]; rfl
  simp only [hzero_chunk, Finset.sum_const_zero, Matrix.mulVec_zero, ite_self, add_zero]

private lemma literal_group_sum_ne_zero
    {A : Fin 4 → Fin 12 → Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 8)
    {Ψ₄ : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    {hdvd : (2 + 1 : ℕ) ∣ 5 + 4} {hbound : 2 * 2 * code2GroupCount 5 4 2 ≤ 8 + 4}
    {c : Fin 9 → Fin (code2Subpacket 5 4 2 4) → ZMod 2}
    {v1 : Fin (code2GroupCount 5 4 2)} {a0 : Fin (code2GridLen 5 4 2)}
    (hv1 : v1 = (1 : Fin 3)) (ha0 : a0 = (0 : Fin 8)) (hc5 : chunk 4 8 (c 5) (0 : Fin 8) ≠ 0)
    (hother0 : ∀ i : Fin 4,
      literalAppendixEOtherSum 8 5 4 2 4 (by decide) hdvd hbound A 1 1 1 Ψ₄ c v1 a0 i = 0)
    (g : Fin 2 → Fin 4 → ZMod 2) :
    ∃ i : Fin 4,
      literalAppendixEOtherSum 8 5 4 2 4 (by decide) hdvd hbound A 1 1 1 Ψ₄ c v1 a0 i +
        (∑ u' : Fin 2, A i ⟨2 * v1.1 * 2 + u'.1, code2_groupCol_lt hbound v1 u'⟩ *ᵥ g u') +
        (∑ u' : Fin 2, A i ⟨2 * v1.1 * 2 + 2 + u'.1, code2_groupLastCol_lt hbound v1 u'.2⟩ *ᵥ
          chunk 4 (code2GridLen 5 4 2) (c (code2NodeOfGroupMod hdvd v1 (Fin.last 2)))
            (finReplaceDigit a0 v1 u')) ≠ 0 := by
  have h5_eq : code2NodeOfGroupMod hdvd v1 (Fin.last 2) = (5 : Fin 9) :=
    Fin.ext (by rw [code2NodeOfGroupMod_val, hv1]; rfl)
  have hrep0_eq : (finReplaceDigit a0 v1 0 : Fin 8) = (0 : Fin 8) := by
    rw [hv1, ha0]; ext; decide
  have hex : ∃ i : Fin 4, (∑ u' : Fin 2, A i ⟨4 + u'.1, by omega⟩ *ᵥ g u') +
      (∑ u' : Fin 2, A i ⟨6 + u'.1, by omega⟩ *ᵥ (if u' = 0 then chunk 4 8 (c 5) (0 : Fin 8)
        else chunk 4 8 (c 5) (finReplaceDigit a0 v1 1))) ≠ 0 := by
    by_contra h; push Not at h
    let y : Fin 4 → Fin 4 → ZMod 2 :=
      ![g 0, g 1, chunk 4 8 (c 5) (0 : Fin 8), chunk 4 8 (c 5) (finReplaceDigit a0 v1 1)]
    have hsum : ∀ i : Fin 4, ∑ p : Fin 4, A i (![4, 5, 6, 7] p) *ᵥ y p = 0 := fun i ↦ by
      have hi := h i; rw [Fin.sum_univ_two, Fin.sum_univ_two] at hi
      rw [Fin.sum_univ_four]; simpa [y, add_assoc] using hi
    exact hc5 (baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA (by decide) hsum 2)
  obtain ⟨i, hi⟩ := hex; refine ⟨i, ?_⟩; rw [hother0 i, zero_add]
  have hs1 : (∑ u' : Fin 2, A i ⟨2 * v1.1 * 2 + u'.1, code2_groupCol_lt hbound v1 u'⟩ *ᵥ g u') =
      ∑ u' : Fin 2, A i ⟨4 + u'.1, by omega⟩ *ᵥ g u' := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hv1]; rfl
  have hcol (u' : Fin 2) : (⟨2 * v1.1 * 2 + 2 + u'.1, code2_groupLastCol_lt hbound v1 u'.2⟩ :
      Fin 12) = ⟨6 + u'.1, by omega⟩ := Fin.ext (by simp [hv1])
  have hs2 : (∑ u' : Fin 2, A i ⟨2 * v1.1 * 2 + 2 + u'.1,
        code2_groupLastCol_lt hbound v1 u'.2⟩ *ᵥ
        chunk 4 (code2GridLen 5 4 2) (c (code2NodeOfGroupMod hdvd v1 (Fin.last 2)))
          (finReplaceDigit a0 v1 u')) =
      ∑ u' : Fin 2, A i ⟨6 + u'.1, by omega⟩ *ᵥ (if u' = 0 then chunk 4 8 (c 5) (0 : Fin 8)
        else chunk 4 8 (c 5) (finReplaceDigit a0 v1 1)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h5_eq, hcol 0, hcol 1]
    exact congrArg₂ (· + ·)
      (congrArg (A i ⟨6 + (0 : Fin 2).1, by omega⟩ *ᵥ ·) ((congrArg (chunk 4 8 (c 5))
        hrep0_eq).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm))
      (congrArg (A i ⟨6 + (1 : Fin 2).1, by omega⟩ *ᵥ ·)
        (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).symm)
  rwa [hs1, hs2]

/-- Counterexample over `ZMod 2` satisfying all standing assumptions of Generic Construction 2:
constructing a codeword `c ∈ code2` with `c 0 = c 1 = c 6 = c 7 = 0` and `chunk 4 8 (c 5) 0 ≠ 0`,
both the literal printed summed block-row expression and its `code2GroupAggregatedVec` variant
fail to vanish at `v = 1`, `a = 0`. -/
theorem counterexample_literal_summedBlockRow :
    let A := binaryVandermondeBase 8 4 4 (by decide) (by decide)
    let Ψ₁ : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1
    let Ψ₂ : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1
    let Ψ₃ : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1
    let Ψ₄ := binaryPsi4 4 (by decide)
    TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 8 ∧
      Ψ₁.rank = 4 ∧ Ψ₂.rank = 4 ∧ Ψ₃.rank = 4 ∧ Ψ₄.rank = 4 ∧
      (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 8 ∧
      ∃ c ∈ code2 8 5 4 2 4 A Ψ₁ Ψ₂ Ψ₃ Ψ₄,
        c 0 = 0 ∧ c 1 = 0 ∧ c 6 = 0 ∧ c 7 = 0 ∧
        chunk 4 8 (c 5) (0 : Fin 8) ≠ 0 ∧
        (∃ i : Fin 4,
          literalAppendixESum 8 5 4 2 4 (by decide) (by decide : 3 ∣ 5 + 4)
            (by decide : 2 * 2 * code2GroupCount 5 4 2 ≤ 8 + 4)
            A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c (1 : Fin 3) (0 : Fin 8) i ≠ 0) ∧
        (∃ i : Fin 4,
          literalAppendixESumAgg 8 5 4 2 4 (by decide) (by decide : 3 ∣ 5 + 4)
            (by decide : 2 * 2 * code2GroupCount 5 4 2 ≤ 8 + 4)
            A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c (1 : Fin 3) (0 : Fin 8) i ≠ 0) := by
  dsimp only
  have hdvd : (2 + 1 : ℕ) ∣ 5 + 4 := by decide
  have hbound : 2 * 2 * code2GroupCount 5 4 2 ≤ 8 + 4 := by decide
  let A := binaryVandermondeBase 8 4 4 (by decide) (by decide)
  let Ψ₄ := binaryPsi4 4 (by decide)
  have hA := binaryVandermondeBase_isMDSArrayCode 8 4 4 (by decide) (by decide)
  have h1 := zmod2_one_rank 4; have h4 := binaryPsi4_rank 4 (by decide)
  have hpair := psiPairMatrix_binaryPsi4_rank 4 (by decide)
  have hmds : TauCeti.IsMDSArrayCode (code2 8 5 4 2 4 A 1 1 1 Ψ₄) 5 :=
    code2_isMDSArrayCode_even (by decide) rfl (by decide) hdvd (by decide) hA h1 h1 h1 h4 hpair
  let S : Set (Fin 9) := ↑({0, 1, 5, 6, 7} : Finset (Fin 9))
  have hS : S.ncard = 5 := by rw [Set.ncard_coe_finset]; decide
  let v5 : Fin (code2Subpacket 5 4 2 4) → ZMod 2 :=
    (chunkLinearEquiv (ZMod 2) 4 8).symm fun a ↦ if a = 0 then Pi.single 0 1 else 0
  let target : S → Fin (code2Subpacket 5 4 2 4) → ZMod 2 :=
    fun j ↦ if (j : Fin 9) = 5 then v5 else 0
  let cSub := (hmds.equiv hS).symm target
  let c : Fin 9 → Fin (code2Subpacket 5 4 2 4) → ZMod 2 := cSub.1
  have hcAt : ∀ j ∈ S, c j = if j = 5 then v5 else 0 := fun j hj ↦
    hmds.equiv_symm_apply hS target ⟨j, hj⟩
  have hc0 : c 0 = 0 := by simpa using hcAt 0 (by simp [S])
  have hc1 : c 1 = 0 := by simpa using hcAt 1 (by simp [S])
  have hc5 : c 5 = v5 := by simpa using hcAt 5 (by simp [S])
  have hc6 : c 6 = 0 := by simpa using hcAt 6 (by simp [S])
  have hc7 : c 7 = 0 := by simpa using hcAt 7 (by simp [S])
  have hchunk50 : chunk 4 8 (c 5) 0 = Pi.single (0 : Fin 4) (1 : ZMod 2) := by
    rw [hc5, chunk_chunkLinearEquiv_symm]; simp
  have hchunk50_ne : chunk 4 8 (c 5) (0 : Fin 8) ≠ 0 := fun hz ↦ by
    have h0 := congrFun (hchunk50.symm.trans hz) 0; simp at h0
  let v1 : Fin (code2GroupCount 5 4 2) := (1 : Fin 3)
  let a0 : Fin (code2GridLen 5 4 2) := (0 : Fin 8)
  have hv_other_zero : ∀ v' ∈ Finset.univ.erase v1,
      ∀ w : Fin 2, c (code2NodeOfGroupMod hdvd v' w.castSucc) = 0 := fun v' hv' w ↦ by
    have hvne : v'.1 ≠ 1 := fun heq ↦ (Finset.mem_erase.mp hv').1 (Fin.ext heq)
    have hvlt : v'.1 < 3 := v'.2; have hwlt : w.1 < 2 := w.2
    rcases (by omega : v'.1 = 0 ∨ v'.1 = 2) with hv0 | hv2 <;>
      rcases (by omega : w.1 = 0 ∨ w.1 = 1) with hw0 | hw1
    · rw [(Fin.ext (by rw [code2NodeOfGroupMod_val, hv0, Fin.val_castSucc, hw0]; rfl) :
        code2NodeOfGroupMod hdvd v' w.castSucc = 0)]; exact hc0
    · rw [(Fin.ext (by rw [code2NodeOfGroupMod_val, hv0, Fin.val_castSucc, hw1]; rfl) :
        code2NodeOfGroupMod hdvd v' w.castSucc = 1)]; exact hc1
    · rw [(Fin.ext (by rw [code2NodeOfGroupMod_val, hv2, Fin.val_castSucc, hw0]; rfl) :
        code2NodeOfGroupMod hdvd v' w.castSucc = 6)]; exact hc6
    · rw [(Fin.ext (by rw [code2NodeOfGroupMod_val, hv2, Fin.val_castSucc, hw1]; rfl) :
        code2NodeOfGroupMod hdvd v' w.castSucc = 7)]; exact hc7
  have hother0 : ∀ i : Fin 4,
      literalAppendixEOtherSum 8 5 4 2 4 (by decide) hdvd hbound A 1 1 1 Ψ₄ c v1 a0 i = 0 :=
    fun i ↦ literal_other_sum_eq_zero_of_nodes_zero (by decide) hdvd hbound A 1 1 1 Ψ₄
      hv_other_zero i
  have hlit_ne : ∃ i : Fin 4,
      literalAppendixESum 8 5 4 2 4 (by decide) hdvd hbound A 1 1 1 Ψ₄ c v1 a0 i ≠ 0 := by
    obtain ⟨i, hi⟩ := literal_group_sum_ne_zero hA rfl rfl hchunk50_ne hother0
      (literalAppendixEGroupVec 5 4 2 4 (by decide) hdvd 1 1 1 Ψ₄ c v1)
    exact ⟨i, by rw [literalAppendixESum_def]; exact hi⟩
  have hagg_ne : ∃ i : Fin 4,
      literalAppendixESumAgg 8 5 4 2 4 (by decide) hdvd hbound A 1 1 1 Ψ₄ c v1 a0 i ≠ 0 := by
    obtain ⟨i, hi⟩ := literal_group_sum_ne_zero hA rfl rfl hchunk50_ne hother0
      (code2GroupAggregatedVec hdvd 1 1 1 Ψ₄ c v1 a0)
    exact ⟨i, by rw [literalAppendixESumAgg_def]; exact hi⟩
  exact ⟨hA, h1, h1, h1, h4, hpair, c, cSub.2, hc0, hc1, hc6, hc7, hchunk50_ne, hlit_ne, hagg_ne⟩

end ErrataCounterexamples

end Papers.arxiv_2511_09251
