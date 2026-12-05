module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Makwana, Anupama Panigrahi, Saibal K.
   Pal, "Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher
   for Color Image Encryption: Bio-SNOW", arXiv:2503.06925, https://arxiv.org/abs/2503.06925.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Defs
public import PaperLib.InformationTheory.Coding.DNACode.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bio-SNOW Stream Cipher, RGB Image Encryption, and Cryptographic Metrics

Formalization of Section 2 (FSR preliminaries, `main.tex:106–116`), Section 3.5 (NMAE, PSNR, and
Shannon entropy metrics, `main.tex:331–370`), Section 4 (Bio-SNOW stream cipher,
`main.tex:399–513`), and Section 5 (word alignment, keyspace size $4^{128} = 2^{256}$, and RGB
image encryption, `main.tex:514–642`) of Makwana, Panigrahi, and Pal,
*"Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher for Color
Image Encryption: Bio-SNOW"* (`arXiv:2503.06925`), proved under standard Lean axioms:

* **Section 2 (`main.tex:106–116`)**: General Feedback Shift Register transition `fsrStep`.
* **Section 4.2–4.3 (`main.tex:412–513`)**:
  * 2-bit DNA quad encoding `bitsToQuad` / `encodeBitsToDNA` (`00 ↔ A`, `01 ↔ T`, `10 ↔ C`,
    `11 ↔ G`, `main.tex:456`), reusing `InformationTheory.Coding.Nucleotide`, `DNAWord`,
    `dnaCompl`, and `Cslib.BitString`.
  * Finite-field $\mathbb{F}_4$ quad operations `bioXor` ($\oplus$) and `bioMul` ($\otimes$)
    (`main.tex:474–476, 572`), including full field laws and uniqueness (`bioMul_unique_field`).
  * 256-quad nonlinear coupled FSR update `bioSnowFSRStep` (`main.tex:478–488`), explicit inverse
    `bioSnowFSRStepInv`, and bijectivity `bioSnowFSRStep_bijective` for arbitrary multiplication.
  * Base-4 carry-ripple addition `laneAddAux` / `parallelAdd` on four independent 16-quad lanes
    (`main.tex:489`), proved isomorphic to $(\mathbb{Z}/4^{16}\mathbb{Z})^4$ with zero cross-lane
    carry propagation (`parallelAdd_no_cross_lane_carry`).
  * `transcription` (reusing `InformationTheory.Coding.dnaCompl`), `translation` (parameterized
    over the 4-quad Amino Acid S-Box, external `slide2.png`), `bioRound`, `fsmUpdate`, and
    bijectivity (`bioRound_bijective`, `fsmUpdate_bijective`) for any bijective S-Box.
  * Initialization phase (`initState`, `main.tex:414–441`), keystream generation
    (`keystreamStep`, `keystreamBlock`, `keystreamQuad`, `main.tex:442–450`), symmetric
    bitstring encryption/decryption (`bioSnowEncryptBits_involutive`), and
    `Cslib.Crypto.NonceCipher.Correct` (`bioSnowNonceCipher_correct`).
* **Section 5 (`main.tex:535, 579, 594–600`)**: Word alignment (`bioSnow_word_alignment`: `x`
  64-quad Bio-SNOW blocks equal `4 * x` 32-bit SNOW-3G words in state capacity), keyspace
  cardinality `Fintype.card (DNAWord 128) = 4 ^ 128 = 2 ^ 256`, RGB image encryption
  `bioSnowEncryptImage` with formally verified non-overlapping keystream indexing
  (`imageKeystreamIndex_injective`), decryption correctness (`bioSnowImageNonceCipher_correct`).
* **Section 3.5 (`main.tex:331–370`)**: Guarded `nmae` (Eq. `\eqref{eq:psnr1}`), `psnr`
  (Eq. `\eqref{eq:psnr2}`), and `shannonEntropy` directly recalling
  `Cslib.Probability.PMF.entropy` (Eq. `\eqref{entropyeq}`), including `shannonEntropy_uniform_byte`
  (`= 8` bits for uniform `Fin 256`).
-/

public section

namespace Papers.arxiv_2503_06925

open Cslib Cslib.Crypto InformationTheory.Coding

/-! ### Section 2: General Feedback Shift Register (`main.tex:106–116`) -/

/-- One transition step of an `(m + 1)`-cell Feedback Shift Register with feedback function `f`
(Section 2, `main.tex:106–116`): `s_0(t+1) = f(s(t))` and `s_{k+1}(t+1) = s_k(t)`. -/
def fsrStep {α : Type*} {m : ℕ} (f : (Fin (m + 1) → α) → α) (s : Fin (m + 1) → α) :
    Fin (m + 1) → α :=
  Fin.cons (f s) (fun i : Fin m ↦ s i.castSucc)

/-- Cell `0` of `fsrStep f s` equals the feedback value `f s` (`main.tex:115`). -/
@[simp]
theorem fsrStep_zero {α : Type*} {m : ℕ} (f : (Fin (m + 1) → α) → α) (s : Fin (m + 1) → α) :
    fsrStep f s 0 = f s := by
  simp [fsrStep]

/-- Cell `i.succ` of `fsrStep f s` shifts from cell `i.castSucc` (`main.tex:109–114`). -/
@[simp]
theorem fsrStep_succ {α : Type*} {m : ℕ} (f : (Fin (m + 1) → α) → α) (s : Fin (m + 1) → α)
    (i : Fin m) :
    fsrStep f s i.succ = s i.castSucc := by
  simp [fsrStep]

/-! ### Section 4.2–4.3: DNA Quad Encoding and $\mathbb{F}_4$ Operations (`BioXOR`, `BioMUL`) -/

/-- The paper's 2-bit-to-DNA encoding (`main.tex:456`):
`00 ↔ A`, `01 ↔ T`, `10 ↔ C`, `11 ↔ G`. -/
def bitsToQuad : (Bool × Bool) ≃ Nucleotide where
  toFun
    | (false, false) => .A
    | (false, true) => .T
    | (true, false) => .C
    | (true, true) => .G
  invFun
    | .A => (false, false)
    | .T => (false, true)
    | .C => (true, false)
    | .G => (true, true)
  left_inv x := by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv q := by cases q <;> rfl

/-- Bijection encoding a `2 * k`-bit string (`Cslib.BitString (2 * k)`) into a `k`-quad DNA word
(`InformationTheory.Coding.DNAWord k`, `main.tex:455–457`). -/
def encodeBitsToDNA (k : ℕ) : BitString (2 * k) ≃ DNAWord k where
  toFun m i := bitsToQuad (m ⟨2 * i.val, by omega⟩, m ⟨2 * i.val + 1, by omega⟩)
  invFun b j :=
    if j.val % 2 = 0 then (bitsToQuad.symm (b ⟨j.val / 2, by omega⟩)).1
    else (bitsToQuad.symm (b ⟨j.val / 2, by omega⟩)).2
  left_inv m := by
    funext j
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceIte, Equiv.symm_apply_apply]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · simp only [h, ↓reduceIte, Equiv.symm_apply_apply]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv b := by
    funext i
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have h1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨(2 * i.val) / 2, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
    simp only [h0, h1, ↓reduceIte, hd0, hd1, Prod.mk.eta, Equiv.apply_symm_apply]

/-- `BioXOR` ($\oplus$) on DNA quads (Section 4.3 item 1, `main.tex:474`): bitwise XOR under the
paper's `00 ↔ A, 01 ↔ T, 10 ↔ C, 11 ↔ G` encoding, making `(Nucleotide, bioXor)` the additive
group of $\mathbb{F}_4$ with zero `A`. -/
def bioXor (x y : Nucleotide) : Nucleotide :=
  bitsToQuad ((bitsToQuad.symm x).1 ^^ (bitsToQuad.symm y).1,
    (bitsToQuad.symm x).2 ^^ (bitsToQuad.symm y).2)

/-- `BioMUL` ($\otimes$) on DNA quads (Section 4.3 item 2 & Section 5.2 item 1,
`main.tex:476, 572`): the unique finite-field $\mathbb{F}_4$ multiplication with additive identity
`A` (`0`) and multiplicative identity `T` (`1`). -/
def bioMul : Nucleotide → Nucleotide → Nucleotide
  | .A, _ => .A
  | _, .A => .A
  | .T, y => y
  | x, .T => x
  | .C, .C => .G
  | .C, .G => .T
  | .G, .C => .T
  | .G, .G => .C

/-- `BioXOR` is commutative. -/
theorem bioXor_comm (x y : Nucleotide) : bioXor x y = bioXor y x := by
  cases x <;> cases y <;> rfl

/-- `BioXOR` is associative. -/
theorem bioXor_assoc (x y z : Nucleotide) :
    bioXor (bioXor x y) z = bioXor x (bioXor y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- `A` (`00`) is the left identity of `BioXOR`. -/
@[simp]
theorem bioXor_A_left (x : Nucleotide) : bioXor .A x = x := by
  cases x <;> rfl

/-- `A` (`00`) is the right identity of `BioXOR`. -/
@[simp]
theorem bioXor_A_right (x : Nucleotide) : bioXor x .A = x := by
  cases x <;> rfl

/-- Every quad is its own `BioXOR` inverse: `x ⊕ x = A`. -/
@[simp]
theorem bioXor_self (x : Nucleotide) : bioXor x x = .A := by
  cases x <;> rfl

/-- Right cancellation for `BioXOR`: `(x ⊕ y) ⊕ y = x`. -/
@[simp]
theorem bioXor_cancel_right (x y : Nucleotide) : bioXor (bioXor x y) y = x := by
  cases x <;> cases y <;> rfl

/-- Left cancellation for `BioXOR`: `x ⊕ (x ⊕ y) = y`. -/
@[simp]
theorem bioXor_cancel_left (x y : Nucleotide) : bioXor x (bioXor x y) = y := by
  cases x <;> cases y <;> rfl

/-- `BioXOR` with `T` (`01`) equals the Watson–Crick complement (`Nucleotide.compl`). -/
theorem bioXor_T_eq_compl (x : Nucleotide) : bioXor x .T = x.compl := by
  cases x <;> rfl

/-- `BioMUL` is commutative. -/
theorem bioMul_comm (x y : Nucleotide) : bioMul x y = bioMul y x := by
  cases x <;> cases y <;> rfl

/-- `BioMUL` is associative. -/
theorem bioMul_assoc (x y z : Nucleotide) :
    bioMul (bioMul x y) z = bioMul x (bioMul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- `A` is the absorbing zero of `BioMUL`. -/
@[simp]
theorem bioMul_A_left (x : Nucleotide) : bioMul .A x = .A := by
  cases x <;> rfl

/-- `T` is the multiplicative identity of `BioMUL`. -/
@[simp]
theorem bioMul_T_left (x : Nucleotide) : bioMul .T x = x := by
  cases x <;> rfl

/-- `BioMUL` distributes over `BioXOR`. -/
theorem bioMul_distrib_left (x y z : Nucleotide) :
    bioMul x (bioXor y z) = bioXor (bioMul x y) (bioMul x z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Every nonzero quad (`x ≠ A`) has a multiplicative inverse under `BioMUL`. -/
theorem bioMul_exists_inv (x : Nucleotide) (hx : x ≠ .A) : ∃ y : Nucleotide, bioMul x y = .T := by
  cases x with
  | A => exact absurd rfl hx
  | T => exact ⟨.T, rfl⟩
  | C => exact ⟨.G, rfl⟩
  | G => exact ⟨.C, rfl⟩

/-- Uniqueness of the $\mathbb{F}_4$ `BioMUL` table: `bioMul` is the **unique** binary operation
on `Nucleotide` making `(Nucleotide, bioXor, m)` a field with zero `A` and unit `T`. -/
theorem bioMul_unique_field (m : Nucleotide → Nucleotide → Nucleotide)
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hdistrib_l : ∀ x y z, m x (bioXor y z) = bioXor (m x y) (m x z))
    (hdistrib_r : ∀ x y z, m (bioXor x y) z = bioXor (m x z) (m y z))
    (hzero_l : ∀ x, m .A x = .A)
    (hzero_r : ∀ x, m x .A = .A)
    (hone_l : ∀ x, m .T x = x)
    (hone_r : ∀ x, m x .T = x)
    (hinv : ∀ x, x ≠ .A → ∃ y, m x y = .T) :
    m = bioMul := by
  have hcancel : ∀ x y z, x ≠ .A → m x y = m x z → y = z := by
    intro x y z hx hxy
    have hdiff : m x (bioXor y z) = .A := by
      rw [hdistrib_l, hxy, bioXor_self]
    have hne : bioXor y z = .A := by
      by_contra hbz
      obtain ⟨w, hw⟩ := hinv (bioXor y z) hbz
      have h1 : m (m x (bioXor y z)) w = .A := by rw [hdiff, hzero_l]
      have h2 : m (m x (bioXor y z)) w = x := by rw [hassoc, hw, hone_r]
      exact hx (h2.symm.trans h1)
    calc
      y = bioXor y .A := (bioXor_A_right y).symm
      _ = bioXor y (bioXor y z) := by rw [hne]
      _ = z := bioXor_cancel_left y z
  have hG : Nucleotide.G = bioXor .C .T := rfl
  have hCC : m .C .C = .G := by
    cases hval : m .C .C with
    | G => rfl
    | A =>
        have hEq : m .C .C = m .C .A := hval.trans (hzero_r .C).symm
        exact absurd (hcancel .C .C .A (by decide) hEq) (by decide)
    | C =>
        have hEq : m .C .C = m .C .T := hval.trans (hone_r .C).symm
        exact absurd (hcancel .C .C .T (by decide) hEq) (by decide)
    | T =>
        have hCG : m .C .G = .G := by
          rw [hG, hdistrib_l, hval, hone_r]
          rfl
        have hGG : m .G .G = .A := by
          calc
            m .G .G = m (bioXor .C .T) .G := by rw [← hG]
            _ = bioXor (m .C .G) (m .T .G) := hdistrib_r .C .T .G
            _ = bioXor .G .G := by rw [hCG, hone_l]
            _ = .A := bioXor_self .G
        have hEq : m .G .G = m .G .A := hGG.trans (hzero_r .G).symm
        exact absurd (hcancel .G .G .A (by decide) hEq) (by decide)
  have hCG : m .C .G = .T := by
    rw [hG, hdistrib_l, hCC, hone_r]
    rfl
  have hGC : m .G .C = .T := by
    rw [hG, hdistrib_r, hCC, hone_l]
    rfl
  have hGG : m .G .G = .C := by
    calc
      m .G .G = m (bioXor .C .T) .G := by rw [← hG]
      _ = bioXor (m .C .G) (m .T .G) := hdistrib_r .C .T .G
      _ = bioXor .T .G := by rw [hCG, hone_l]
      _ = .C := rfl
  funext x y
  cases x <;> cases y
  · exact hzero_l .A
  · exact hzero_l .C
  · exact hzero_l .T
  · exact hzero_l .G
  · exact hzero_r .C
  · exact hCC
  · exact hone_r .C
  · exact hCG
  · exact hone_l .A
  · exact hone_l .C
  · exact hone_l .T
  · exact hone_l .G
  · exact hzero_r .G
  · exact hGC
  · exact hone_r .G
  · exact hGG

/-- Coordinatewise `BioXOR` on `k`-quad DNA words (`DNAWord k`). -/
def bioXorWord {k : ℕ} (x y : DNAWord k) : DNAWord k :=
  fun i ↦ bioXor (x i) (y i)

/-- Entrywise characterization of `bioXorWord`. -/
theorem bioXorWord_apply {k : ℕ} (x y : DNAWord k) (i : Fin k) :
    bioXorWord x y i = bioXor (x i) (y i) := by
  rfl

/-- Right cancellation for coordinatewise `BioXOR` on DNA words. -/
@[simp]
theorem bioXorWord_cancel_right {k : ℕ} (x y : DNAWord k) :
    bioXorWord (bioXorWord x y) y = x := by
  funext i
  simp [bioXorWord_apply]

/-! ### Section 4.3: Bio-SNOW 256-Quad Nonlinear FSR Update (`main.tex:478–488`) -/

/-- Combined 256-quad FSR state of Bio-SNOW (`s_0..s_{127}` for FSR-A and `s_{128}..s_{255}`
for FSR-B, Section 4.1, `main.tex:402`). -/
abbrev BioSnowFSR : Type := DNAWord 256

/-- One update step of the Bio-SNOW coupled nonlinear FSRs (Section 4.3 item 3,
`main.tex:478–488`), parameterized over the quad multiplication `mul` (defaulting to `bioMul`). -/
def bioSnowFSRStep (mul : Nucleotide → Nucleotide → Nucleotide) (s : BioSnowFSR) : BioSnowFSR :=
  let t1 := bioXor (bioXor (bioXor (s ⟨100, by omega⟩) (s ⟨127, by omega⟩))
    (mul (s ⟨126, by omega⟩) (s ⟨125, by omega⟩))) (s ⟨249, by omega⟩)
  let t2 := bioXor (bioXor (bioXor (s ⟨240, by omega⟩) (s ⟨255, by omega⟩))
    (mul (s ⟨253, by omega⟩) (s ⟨254, by omega⟩))) (s ⟨114, by omega⟩)
  fun i ↦
    if _ : i.val = 0 then t2
    else if _ : i.val < 128 then s ⟨i.val - 1, by omega⟩
    else if _ : i.val = 128 then t1
    else s ⟨i.val - 1, by omega⟩

/-- Explicit inverse of `bioSnowFSRStep` recovering `s_{127}` from `t1 = s'_{128}` and `s_{255}`
from `t2 = s'_0`. -/
def bioSnowFSRStepInv (mul : Nucleotide → Nucleotide → Nucleotide) (s' : BioSnowFSR) :
    BioSnowFSR :=
  let s127 := bioXor (bioXor (bioXor (s' ⟨128, by omega⟩) (s' ⟨101, by omega⟩))
    (mul (s' ⟨127, by omega⟩) (s' ⟨126, by omega⟩))) (s' ⟨250, by omega⟩)
  let s255 := bioXor (bioXor (bioXor (s' ⟨0, by omega⟩) (s' ⟨241, by omega⟩))
    (mul (s' ⟨254, by omega⟩) (s' ⟨255, by omega⟩))) (s' ⟨115, by omega⟩)
  fun i ↦
    if _ : i.val < 127 then s' ⟨i.val + 1, by omega⟩
    else if _ : i.val = 127 then s127
    else if _ : i.val < 255 then s' ⟨i.val + 1, by omega⟩
    else s255

private lemma bioXor_four_inv (a b c d : Nucleotide) :
    bioXor (bioXor (bioXor (bioXor (bioXor (bioXor a b) c) d) a) c) d = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma bioXor_four_inv' (a b c d : Nucleotide) :
    bioXor (bioXor (bioXor a (bioXor (bioXor (bioXor b a) c) d)) c) d = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `bioSnowFSRStepInv` is a left inverse of `bioSnowFSRStep` for **every** multiplication `mul`. -/
theorem bioSnowFSRStepInv_left_inv (mul : Nucleotide → Nucleotide → Nucleotide)
    (s : BioSnowFSR) :
    bioSnowFSRStepInv mul (bioSnowFSRStep mul s) = s := by
  funext i
  by_cases h1 : i.val < 127
  · simp only [bioSnowFSRStepInv, h1, ↓reduceDIte, bioSnowFSRStep]
    have h0 : ¬(i.val + 1 = 0) := by omega
    have h128 : i.val + 1 < 128 := by omega
    simp only [h0, h128, ↓reduceDIte]
    congr 1
  · by_cases h2 : i.val = 127
    · have hi : i = ⟨127, by decide⟩ := Fin.ext h2
      rw [hi]
      simp only [bioSnowFSRStepInv, bioSnowFSRStep]
      exact bioXor_four_inv (s ⟨100, by omega⟩) (s ⟨127, by omega⟩)
        (mul (s ⟨126, by omega⟩) (s ⟨125, by omega⟩)) (s ⟨249, by omega⟩)
    · by_cases h3 : i.val < 255
      · simp only [bioSnowFSRStepInv, h1, h2, h3, ↓reduceDIte, bioSnowFSRStep]
        have h0 : ¬(i.val + 1 = 0) := by omega
        have h128 : ¬(i.val + 1 < 128) := by omega
        have h128eq : ¬(i.val + 1 = 128) := by omega
        simp only [h0, h128, h128eq, ↓reduceDIte]
        congr 1
      · have hi : i = ⟨255, by decide⟩ := Fin.ext (by dsimp only; omega)
        rw [hi]
        simp only [bioSnowFSRStepInv, bioSnowFSRStep]
        exact bioXor_four_inv (s ⟨240, by omega⟩) (s ⟨255, by omega⟩)
          (mul (s ⟨253, by omega⟩) (s ⟨254, by omega⟩)) (s ⟨114, by omega⟩)

/-- `bioSnowFSRStepInv` is a right inverse of `bioSnowFSRStep` for every multiplication `mul`. -/
theorem bioSnowFSRStepInv_right_inv (mul : Nucleotide → Nucleotide → Nucleotide)
    (s' : BioSnowFSR) :
    bioSnowFSRStep mul (bioSnowFSRStepInv mul s') = s' := by
  funext i
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
    rw [hi]
    simp only [bioSnowFSRStep, bioSnowFSRStepInv]
    exact bioXor_four_inv' (s' ⟨241, by omega⟩) (s' ⟨0, by omega⟩)
      (mul (s' ⟨254, by omega⟩) (s' ⟨255, by omega⟩)) (s' ⟨115, by omega⟩)
  · by_cases h128 : i.val < 128
    · simp only [bioSnowFSRStep, h0, h128, ↓reduceDIte, bioSnowFSRStepInv]
      have h127 : i.val - 1 < 127 := by omega
      simp only [h127, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · by_cases h128eq : i.val = 128
      · have hi : i = ⟨128, by decide⟩ := Fin.ext h128eq
        rw [hi]
        simp only [bioSnowFSRStep, bioSnowFSRStepInv]
        exact bioXor_four_inv' (s' ⟨101, by omega⟩) (s' ⟨128, by omega⟩)
          (mul (s' ⟨127, by omega⟩) (s' ⟨126, by omega⟩)) (s' ⟨250, by omega⟩)
      · simp only [bioSnowFSRStep, h0, h128, h128eq, ↓reduceDIte, bioSnowFSRStepInv]
        have h127 : ¬(i.val - 1 < 127) := by omega
        have h127eq : ¬(i.val - 1 = 127) := by omega
        have h255 : i.val - 1 < 255 := by omega
        simp only [h127, h127eq, h255, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        omega

/-- The Bio-SNOW 256-quad FSR update is a **bijection** on the $4^{256}$-element FSR state space
(zero state-space collapse during initialization or keystream stepping). -/
theorem bioSnowFSRStep_bijective (mul : Nucleotide → Nucleotide → Nucleotide) :
    Function.Bijective (bioSnowFSRStep mul) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨bioSnowFSRStepInv mul, bioSnowFSRStepInv_left_inv mul, bioSnowFSRStepInv_right_inv mul⟩

/-! ### Section 4.3: `ParallelAdd` (Four Independent 16-Quad Base-4 Lanes, `main.tex:489`) -/

/-- Base-4 digit encoding on `Nucleotide` matching `00=A→0, 01=T→1, 10=C→2, 11=G→3`. -/
def quadDigit : Nucleotide ≃ Fin 4 where
  toFun
    | .A => 0
    | .T => 1
    | .C => 2
    | .G => 3
  invFun
    | ⟨0, _⟩ => .A
    | ⟨1, _⟩ => .T
    | ⟨2, _⟩ => .C
    | ⟨3, _⟩ => .G
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Natural-number value of a `k`-quad lane in base `4` (least-significant quad at index `0`). -/
def laneVal : {k : ℕ} → DNAWord k → ℕ
  | 0, _ => 0
  | k + 1, u => (quadDigit (u 0)).val + 4 * laneVal (fun i : Fin k ↦ u i.succ)

/-- Decoding a natural number modulo `4 ^ k` into a `k`-quad base-4 lane. -/
def laneOfNat : (k : ℕ) → ℕ → DNAWord k
  | 0, _ => Fin.elim0
  | k + 1, n => Fin.cons (quadDigit.symm ⟨n % 4, Nat.mod_lt n (by decide)⟩) (laneOfNat k (n / 4))

/-- Carry-ripple base-4 addition on a `k`-quad lane with incoming carry `c`, returning
`(sumLane, carryOut)` (`main.tex:489`). -/
def laneAddAux : (k : ℕ) → DNAWord k → DNAWord k → ℕ → DNAWord k × ℕ
  | 0, _, _, c => (Fin.elim0, c)
  | k + 1, u, v, c =>
      let s := (quadDigit (u 0)).val + (quadDigit (v 0)).val + c
      let d : Fin 4 := ⟨s % 4, Nat.mod_lt s (by decide)⟩
      let recRes := laneAddAux k (fun i ↦ u i.succ) (fun i ↦ v i.succ) (s / 4)
      (Fin.cons (quadDigit.symm d) recRes.1, recRes.2)

/-- Base-4 carry-ripple addition on a `k`-quad lane, discarding carry out of quad `k - 1`
(`main.tex:489` sets `k = 16`). -/
def laneAdd {k : ℕ} (u v : DNAWord k) : DNAWord k :=
  (laneAddAux k u v 0).1

/-- Every `k`-quad base-4 value is strictly less than `4 ^ k`. -/
theorem laneVal_lt : ∀ {k : ℕ} (u : DNAWord k), laneVal u < 4 ^ k
  | 0, _ => by simp [laneVal]
  | k + 1, u => by
      have ih := laneVal_lt (fun i : Fin k ↦ u i.succ)
      have h0 : (quadDigit (u 0)).val < 4 := (quadDigit (u 0)).isLt
      simp only [laneVal, pow_succ']
      omega

/-- Carry-ripple arithmetic identity for `laneAddAux`. -/
theorem laneVal_laneAddAux :
    ∀ (k : ℕ) (u v : DNAWord k) (c : ℕ),
      laneVal (laneAddAux k u v c).1 + (laneAddAux k u v c).2 * 4 ^ k =
        laneVal u + laneVal v + c
  | 0, _, _, c => by simp [laneAddAux, laneVal]
  | k + 1, u, v, c => by
      have ih := laneVal_laneAddAux k (fun i ↦ u i.succ) (fun i ↦ v i.succ)
        (((quadDigit (u 0)).val + (quadDigit (v 0)).val + c) / 4)
      simp only [laneAddAux, laneVal, Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply]
      set s := (quadDigit (u 0)).val + (quadDigit (v 0)).val + c
      have hs : s = (quadDigit (u 0)).val + (quadDigit (v 0)).val + c := rfl
      have hdiv : s % 4 + 4 * (s / 4) = s := Nat.mod_add_div s 4
      have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
      have heta :
          (fun i : Fin k ↦ (laneAddAux k (fun j ↦ u j.succ) (fun j ↦ v j.succ) (s / 4)).1 i) =
          (laneAddAux k (fun j ↦ u j.succ) (fun j ↦ v j.succ) (s / 4)).1 := rfl
      rw [heta, hpow]
      linarith [ih, hdiv, hs]

/-- `laneOfNat k (laneVal u) = u`. -/
theorem laneOfNat_laneVal : ∀ {k : ℕ} (u : DNAWord k), laneOfNat k (laneVal u) = u
  | 0, u => by funext i; exact Fin.elim0 i
  | k + 1, u => by
      have ih := laneOfNat_laneVal (fun i : Fin k ↦ u i.succ)
      have h0 : (quadDigit (u 0)).val < 4 := (quadDigit (u 0)).isLt
      have hmod : laneVal u % 4 = (quadDigit (u 0)).val := by
        simp only [laneVal]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      have hdiv : laneVal u / 4 = laneVal (fun i : Fin k ↦ u i.succ) := by
        simp only [laneVal]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4), Nat.div_eq_of_lt h0, zero_add]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [laneOfNat, Fin.cons_zero]
        have hfin : (⟨laneVal u % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = quadDigit (u 0) :=
          Fin.ext hmod
        rw [hfin, Equiv.symm_apply_apply]
      · intro j
        simp only [laneOfNat, Fin.cons_succ, hdiv, ih]

/-- `laneVal (laneOfNat k n) = n % 4 ^ k`. -/
theorem laneVal_laneOfNat : ∀ (k n : ℕ), laneVal (laneOfNat k n) = n % 4 ^ k
  | 0, n => by simp [laneVal, Nat.mod_one]
  | k + 1, n => by
      have ih := laneVal_laneOfNat k (n / 4)
      simp only [laneOfNat, laneVal, Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply, ih,
        pow_succ']
      have hlt : n % 4 + 4 * (n / 4 % 4 ^ k) < 4 * 4 ^ k := by
        have h1 : n % 4 < 4 := Nat.mod_lt n (by decide)
        have h2 : n / 4 % 4 ^ k < 4 ^ k := Nat.mod_lt _ (pow_pos (by decide) k)
        omega
      have heq : n = n % 4 + 4 * (n / 4 % 4 ^ k) + (n / 4 / 4 ^ k) * (4 * 4 ^ k) := by
        have h1 := Nat.mod_add_div n 4
        have h2 := Nat.mod_add_div (n / 4) (4 ^ k)
        linarith
      conv_rhs => rw [heq]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Bijection identifying a `k`-quad base-4 lane with `ZMod (4 ^ k)`. -/
def laneToZMod (k : ℕ) : DNAWord k ≃ ZMod (4 ^ k) where
  toFun u := (laneVal u : ZMod (4 ^ k))
  invFun x := laneOfNat k x.val
  left_inv u := by
    dsimp only
    have hlt : laneVal u < 4 ^ k := laneVal_lt u
    have : NeZero (4 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hval : ((laneVal u : ZMod (4 ^ k))).val = laneVal u := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, laneOfNat_laneVal]
  right_inv x := by
    dsimp only
    have : NeZero (4 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hlt : x.val < 4 ^ k := ZMod.val_lt x
    rw [laneVal_laneOfNat, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

/-- Carry-ripple addition on a `k`-quad lane matches exact addition in `ZMod (4 ^ k)`. -/
theorem laneToZMod_laneAdd {k : ℕ} (u v : DNAWord k) :
    laneToZMod k (laneAdd u v) = laneToZMod k u + laneToZMod k v := by
  have h := laneVal_laneAddAux k u v 0
  simp only [add_zero] at h
  change (laneVal (laneAddAux k u v 0).1 : ZMod (4 ^ k)) =
    (laneVal u : ZMod (4 ^ k)) + (laneVal v : ZMod (4 ^ k))
  have hc : ((laneVal (laneAddAux k u v 0).1 + (laneAddAux k u v 0).2 * 4 ^ k : ℕ) :
      ZMod (4 ^ k)) = ((laneVal u + laneVal v : ℕ) : ZMod (4 ^ k)) :=
    congrArg (Nat.cast : ℕ → ZMod (4 ^ k)) h
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_add] at hc
  exact hc

/-- `ParallelAdd(u, v)` on 64-quad blocks (Section 4.3 item 4, `main.tex:489`): splits `u` and `v`
into four independent 16-quad lanes and applies `laneAdd` within each lane, with no carry
crossing lane boundaries. -/
def parallelAdd (u v : DNAWord 64) : DNAWord 64 :=
  fun i ↦
    let b := i.val / 16
    let j : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
    let ul : DNAWord 16 := fun r ↦ u ⟨16 * b + r.val, by omega⟩
    let vl : DNAWord 16 := fun r ↦ v ⟨16 * b + r.val, by omega⟩
    laneAdd ul vl j

/-- Extracting lane `b ∈ Fin 4` (16 consecutive quads) of a 64-quad block. -/
def getLane (u : DNAWord 64) (b : Fin 4) : DNAWord 16 :=
  fun r ↦ u ⟨16 * b.val + r.val, by omega⟩

/-- Entrywise formula for `getLane`. -/
theorem getLane_apply (u : DNAWord 64) (b : Fin 4) (r : Fin 16) :
    getLane u b r = u ⟨16 * b.val + r.val, by omega⟩ := by
  rfl

/-- Lane `b` of `parallelAdd u v` equals `laneAdd (getLane u b) (getLane v b)`. -/
theorem getLane_parallelAdd (u v : DNAWord 64) (b : Fin 4) :
    getLane (parallelAdd u v) b = laneAdd (getLane u b) (getLane v b) := by
  funext r
  have hdiv : (16 * b.val + r.val) / 16 = b.val := by omega
  have hmod : (16 * b.val + r.val) % 16 = r.val := by omega
  simp only [getLane, parallelAdd, hdiv]
  have hfin : (⟨(16 * b.val + r.val) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = r :=
    Fin.ext hmod
  rw [hfin]
  rfl

/-- Concrete base-4 overflow witness for `parallelAdd`: adding `T` (`1`) to lane `0` filled with
`G` (`3`) wraps all 16 quads of lane `0` to `A` (`0`) without carrying into quad `16` (start of
lane `1`, `main.tex:489`). -/
theorem parallelAdd_lane0_overflow :
    let u : DNAWord 64 := fun i ↦ if i.val < 16 then .G else .A
    let v : DNAWord 64 := fun i ↦ if i.val = 0 then .T else .A
    parallelAdd u v ⟨0, by omega⟩ = .A ∧
    parallelAdd u v ⟨1, by omega⟩ = .A ∧
    parallelAdd u v ⟨16, by omega⟩ = .A := by
  intro u v
  have h0 : ∀ (k : ℕ), laneVal (fun _ : Fin k ↦ Nucleotide.A) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change 0 + 4 * laneVal (fun _ : Fin k ↦ Nucleotide.A) = 0
        rw [ih]
  have hl0 : getLane (parallelAdd u v) 0 = fun _ ↦ .A := by
    apply (laneToZMod 16).injective
    rw [getLane_parallelAdd, laneToZMod_laneAdd]
    have hu : laneVal (getLane u 0) = 4 ^ 16 - 1 := by
      have h : ∀ (k : ℕ), laneVal (fun _ : Fin k ↦ Nucleotide.G) = 4 ^ k - 1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            change 3 + 4 * laneVal (fun _ : Fin k ↦ Nucleotide.G) = 4 ^ (k + 1) - 1
            rw [ih, pow_succ']
            have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
            omega
      have heq : getLane u 0 = fun _ : Fin 16 ↦ Nucleotide.G := by
        funext r
        simp [getLane, u, r.isLt]
      rw [heq]
      exact h 16
    have hv : laneVal (getLane v 0) = 1 := by
      have htail : (fun i : Fin 15 ↦ getLane v 0 i.succ) = fun _ ↦ Nucleotide.A := by
        funext i
        simp [getLane, v]
      change (quadDigit (getLane v 0 0)).val + 4 * laneVal (fun i : Fin 15 ↦ getLane v 0 i.succ) = 1
      rw [htail, h0 15]
      rfl
    change ((laneVal (getLane u 0) : ZMod (4 ^ 16)) + (laneVal (getLane v 0) : ZMod (4 ^ 16))) =
      (laneVal (fun _ : Fin 16 ↦ Nucleotide.A) : ZMod (4 ^ 16))
    rw [hu, hv, h0 16, ← Nat.cast_add]
    have hsum : 4 ^ 16 - 1 + 1 = 4 ^ 16 := by
      have hp : 1 ≤ 4 ^ 16 := Nat.one_le_pow 16 4 (by decide)
      omega
    rw [hsum, ZMod.natCast_self, Nat.cast_zero]
  have hl1 : getLane (parallelAdd u v) 1 = fun _ ↦ .A := by
    apply (laneToZMod 16).injective
    rw [getLane_parallelAdd, laneToZMod_laneAdd]
    have hu1 : getLane u 1 = fun _ ↦ .A := by
      funext r; simp [getLane, u]
    have hv1 : getLane v 1 = fun _ ↦ .A := by
      funext r; simp [getLane, v]
    rw [hu1, hv1]
    change ((laneVal (fun _ : Fin 16 ↦ Nucleotide.A) : ZMod (4 ^ 16)) +
      (laneVal (fun _ : Fin 16 ↦ Nucleotide.A) : ZMod (4 ^ 16))) =
      (laneVal (fun _ : Fin 16 ↦ Nucleotide.A) : ZMod (4 ^ 16))
    rw [h0 16, Nat.cast_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · simpa [getLane_apply] using congrFun hl0 ⟨0, by decide⟩
  · simpa [getLane_apply] using congrFun hl0 ⟨1, by decide⟩
  · simpa [getLane_apply] using congrFun hl1 ⟨0, by decide⟩

private theorem ext_of_getLane {u v : DNAWord 64} (h : ∀ b : Fin 4, getLane u b = getLane v b) :
    u = v := by
  funext i
  have hb : i.val / 16 < 4 := by omega
  have hi := congrFun (h ⟨i.val / 16, hb⟩) ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
  have hidx : (⟨16 * (i.val / 16) + i.val % 16, by omega⟩ : Fin 64) = i :=
    Fin.ext (by dsimp only; omega)
  simpa [getLane, hidx] using hi

/-- `ParallelAdd` is commutative. -/
theorem parallelAdd_comm (u v : DNAWord 64) : parallelAdd u v = parallelAdd v u := by
  apply ext_of_getLane
  intro b
  apply (laneToZMod 16).injective
  rw [getLane_parallelAdd, getLane_parallelAdd, laneToZMod_laneAdd, laneToZMod_laneAdd, add_comm]

/-- `ParallelAdd` is associative. -/
theorem parallelAdd_assoc (u v w : DNAWord 64) :
    parallelAdd (parallelAdd u v) w = parallelAdd u (parallelAdd v w) := by
  apply ext_of_getLane
  intro b
  apply (laneToZMod 16).injective
  simp only [getLane_parallelAdd, laneToZMod_laneAdd, add_assoc]

/-- For fixed `u`, `v ↦ parallelAdd u v` is a bijection on `DNAWord 64`. -/
theorem parallelAdd_bijective_right (u : DNAWord 64) :
    Function.Bijective (fun v ↦ parallelAdd u v) := by
  let inv : DNAWord 64 → DNAWord 64 := fun w i ↦
    let b : Fin 4 := ⟨i.val / 16, by omega⟩
    let j : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
    (laneToZMod 16).symm (laneToZMod 16 (getLane w b) - laneToZMod 16 (getLane u b)) j
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro v
    apply ext_of_getLane
    intro b
    apply (laneToZMod 16).injective
    have hlane : getLane (inv (parallelAdd u v)) b =
        (laneToZMod 16).symm
          (laneToZMod 16 (getLane (parallelAdd u v) b) - laneToZMod 16 (getLane u b)) := by
      funext r
      have hdiv : (⟨(16 * b.val + r.val) / 16, by omega⟩ : Fin 4) = b :=
        Fin.ext (by dsimp only; omega)
      have hmod : (⟨(16 * b.val + r.val) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = r :=
        Fin.ext (by dsimp only; omega)
      simp only [getLane, inv, hdiv, hmod]
    rw [hlane, Equiv.apply_symm_apply, getLane_parallelAdd, laneToZMod_laneAdd,
      add_sub_cancel_left]
  · intro w
    apply ext_of_getLane
    intro b
    apply (laneToZMod 16).injective
    have hlane : getLane (inv w) b =
        (laneToZMod 16).symm (laneToZMod 16 (getLane w b) - laneToZMod 16 (getLane u b)) := by
      funext r
      have hdiv : (⟨(16 * b.val + r.val) / 16, by omega⟩ : Fin 4) = b :=
        Fin.ext (by dsimp only; omega)
      have hmod : (⟨(16 * b.val + r.val) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = r :=
        Fin.ext (by dsimp only; omega)
      simp only [getLane, inv, hdiv, hmod]
    rw [getLane_parallelAdd, laneToZMod_laneAdd, hlane, Equiv.apply_symm_apply,
      add_sub_cancel]

/-- Zero cross-lane carry propagation (`main.tex:489`): modifying lane `0` (quads `0..15`)
never alters any entry in lanes `1, 2, 3` (quads `16..63`), even when lane `0` overflows. -/
theorem parallelAdd_no_cross_lane_carry (u₁ u₂ v : DNAWord 64)
    (h : ∀ i : Fin 64, 16 ≤ i.val → u₁ i = u₂ i) (i : Fin 64) (hi : 16 ≤ i.val) :
    parallelAdd u₁ v i = parallelAdd u₂ v i := by
  simp only [parallelAdd]
  have hlane : (fun r : Fin 16 ↦ u₁ ⟨16 * (i.val / 16) + r.val, by omega⟩) =
      (fun r : Fin 16 ↦ u₂ ⟨16 * (i.val / 16) + r.val, by omega⟩) := by
    funext r
    exact h ⟨16 * (i.val / 16) + r.val, by omega⟩ (by dsimp only; omega)
  rw [hlane]

/-! ### Section 4.3: `BioRound` (`Transcription` + `Translation`) & FSM Update -/

/-- Transcription substep of `BioRound` (Section 4.3 item 5(a), `main.tex:492–495`):
replaces `[A, C, G, T] ↦ [T, G, C, A]`, directly recalling `InformationTheory.Coding.dnaCompl`. -/
abbrev transcription : DNAWord 64 → DNAWord 64 := dnaCompl

/-- Transcription is an involution (`dnaCompl_dnaCompl`). -/
theorem transcription_transcription (X : DNAWord 64) :
    transcription (transcription X) = X :=
  dnaCompl_dnaCompl X

/-- Transcription is bijective. -/
theorem transcription_bijective : Function.Bijective transcription :=
  Function.Involutive.bijective transcription_transcription

/-- Translation substep of `BioRound` (Section 4.3 item 5(b), `main.tex:497`): partitions a
64-quad block into 16 consecutive 4-quad groups and applies `sbox` (Amino Acid S-Box, external
`slide2.png`) to each group. -/
def translation (sbox : DNAWord 4 → DNAWord 4) (X : DNAWord 64) : DNAWord 64 :=
  fun i ↦
    let b := i.val / 4
    let j : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    sbox (fun r : Fin 4 ↦ X ⟨4 * b + r.val, by omega⟩) j

/-- `BioRound` (Section 4.3 item 5, `main.tex:490–500`): `Transcription` followed by
`Translation`. -/
def bioRound (sbox : DNAWord 4 → DNAWord 4) (X : DNAWord 64) : DNAWord 64 :=
  translation sbox (transcription X)

/-- `translation` is bijective whenever `sbox` is bijective. -/
theorem translation_bijective {sbox : DNAWord 4 → DNAWord 4} (hs : Function.Bijective sbox) :
    Function.Bijective (translation sbox) := by
  obtain ⟨inv, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hs
  refine Function.bijective_iff_has_inverse.mpr ⟨translation inv, ?_, ?_⟩
  · intro X
    funext i
    simp only [translation]
    have hblk :
        (fun r : Fin 4 ↦
          sbox (fun r' : Fin 4 ↦ X ⟨4 * ((4 * (i.val / 4) + r.val) / 4) + r'.val, by omega⟩)
            ⟨(4 * (i.val / 4) + r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
        sbox (fun r' : Fin 4 ↦ X ⟨4 * (i.val / 4) + r'.val, by omega⟩) := by
      funext r
      have hdiv : (4 * (i.val / 4) + r.val) / 4 = i.val / 4 := by omega
      have hmod : (⟨(4 * (i.val / 4) + r.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r :=
        Fin.ext (by dsimp only; omega)
      simp only [hdiv, hmod]
    rw [hblk, hleft]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · intro Y
    funext i
    simp only [translation]
    have hblk :
        (fun r : Fin 4 ↦
          inv (fun r' : Fin 4 ↦ Y ⟨4 * ((4 * (i.val / 4) + r.val) / 4) + r'.val, by omega⟩)
            ⟨(4 * (i.val / 4) + r.val) % 4, Nat.mod_lt _ (by decide)⟩) =
        inv (fun r' : Fin 4 ↦ Y ⟨4 * (i.val / 4) + r'.val, by omega⟩) := by
      funext r
      have hdiv : (4 * (i.val / 4) + r.val) / 4 = i.val / 4 := by omega
      have hmod : (⟨(4 * (i.val / 4) + r.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r :=
        Fin.ext (by dsimp only; omega)
      simp only [hdiv, hmod]
    rw [hblk, hright]
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- `BioRound` is bijective whenever the Amino Acid S-Box `sbox` is bijective. -/
theorem bioRound_bijective {sbox : DNAWord 4 → DNAWord 4} (hs : Function.Bijective sbox) :
    Function.Bijective (bioRound sbox) :=
  (translation_bijective hs).comp transcription_bijective

/-- The three 64-quad Finite State Machine registers `(R₁, R₂, R₃)` of Bio-SNOW
(Section 4.1, `main.tex:405`). -/
@[ext]
structure BioSnowFSM where
  /-- Register `R₁` (64 quads = 128 bits). -/
  r1 : DNAWord 64
  /-- Register `R₂` (64 quads = 128 bits). -/
  r2 : DNAWord 64
  /-- Register `R₃` (64 quads = 128 bits). -/
  r3 : DNAWord 64
  deriving DecidableEq

/-- FSM update step (Section 4.3 item 6, `main.tex:501–509`):
`R1' = (R2 ParallelAdd R3) ⊕ T2`, `R2' = BioRound(R1)`, `R3' = BioRound(R2)`. -/
def fsmUpdate (sbox : DNAWord 4 → DNAWord 4) (t2 : DNAWord 64) (fsm : BioSnowFSM) :
    BioSnowFSM where
  r1 := bioXorWord (parallelAdd fsm.r2 fsm.r3) t2
  r2 := bioRound sbox fsm.r1
  r3 := bioRound sbox fsm.r2

/-- For every tap `t2` and every bijective S-Box `sbox`, `fsmUpdate sbox t2` is a bijection on
`BioSnowFSM`. -/
theorem fsmUpdate_bijective {sbox : DNAWord 4 → DNAWord 4} (hs : Function.Bijective sbox)
    (t2 : DNAWord 64) :
    Function.Bijective (fsmUpdate sbox t2) := by
  have hbr := bioRound_bijective hs
  constructor
  · intro x y hxy
    have hr2 : bioRound sbox x.r1 = bioRound sbox y.r1 := congrArg BioSnowFSM.r2 hxy
    have hr3 : bioRound sbox x.r2 = bioRound sbox y.r2 := congrArg BioSnowFSM.r3 hxy
    have h1 : x.r1 = y.r1 := hbr.injective hr2
    have h2 : x.r2 = y.r2 := hbr.injective hr3
    have hr1 : bioXorWord (parallelAdd x.r2 x.r3) t2 = bioXorWord (parallelAdd y.r2 y.r3) t2 :=
      congrArg BioSnowFSM.r1 hxy
    have hpa : parallelAdd x.r2 x.r3 = parallelAdd y.r2 y.r3 := by
      have hc := congrArg (fun w ↦ bioXorWord w t2) hr1
      simpa using hc
    rw [h2] at hpa
    have h3 : x.r3 = y.r3 := (parallelAdd_bijective_right y.r2).injective hpa
    exact BioSnowFSM.ext h1 h2 h3
  · intro z
    obtain ⟨x1, hx1⟩ := hbr.surjective z.r2
    obtain ⟨x2, hx2⟩ := hbr.surjective z.r3
    obtain ⟨x3, hx3⟩ := (parallelAdd_bijective_right x2).surjective (bioXorWord z.r1 t2)
    dsimp only at hx3
    refine ⟨⟨x1, x2, x3⟩, ?_⟩
    apply BioSnowFSM.ext
    · change bioXorWord (parallelAdd x2 x3) t2 = z.r1
      rw [hx3, bioXorWord_cancel_right]
    · exact hx1
    · exact hx2

/-! ### Section 4.2: Bio-SNOW Initialization, Keystream, and Encryption (`main.tex:414–460`) -/

/-- Full internal state of Bio-SNOW (`FSR` + `FSM`). -/
@[ext]
structure BioSnowState where
  /-- 256-quad coupled nonlinear FSR state. -/
  fsr : BioSnowFSR
  /-- Three 64-quad FSM registers `(R₁, R₂, R₃)`. -/
  fsm : BioSnowFSM
  deriving DecidableEq

/-- Tap `T₁ = [s_{192}, …, s_{255}]` (`main.tex:430`). -/
def tapT1 (s : BioSnowFSR) : DNAWord 64 :=
  fun i ↦ s ⟨192 + i.val, by omega⟩

/-- Tap `T₂ = [s_0, …, s_{63}]` (`main.tex:431`). -/
def tapT2 (s : BioSnowFSR) : DNAWord 64 :=
  fun i ↦ s ⟨i.val, by omega⟩

/-- Loading the 128-quad key `K` and 128-quad IV `IV` into the 256-quad FSR (`main.tex:422–427`,
with 0-based `IV[0..63]` alignment):
* `s[0..63] = K[64..127]`,
* `s[64..127] = IV[0..63]`,
* `s[128..191] = IV[64..127]`,
* `s[192..255] = K[0..63]`. -/
def loadFSR (K IV : DNAWord 128) : BioSnowFSR :=
  fun i ↦
    if _ : i.val < 64 then K ⟨64 + i.val, by omega⟩
    else if _ : i.val < 128 then IV ⟨i.val - 64, by omega⟩
    else if _ : i.val < 192 then IV ⟨i.val - 64, by omega⟩
    else K ⟨i.val - 192, by omega⟩

/-- Low 64-quad half `K[0..63]` of a 128-quad key. -/
def keyLowHalf (K : DNAWord 128) : DNAWord 64 :=
  fun i ↦ K ⟨i.val, by omega⟩

/-- High 64-quad half `K[64..127]` of a 128-quad key. -/
def keyHighHalf (K : DNAWord 128) : DNAWord 64 :=
  fun i ↦ K ⟨64 + i.val, by omega⟩

/-- One initialization round `t ∈ {1, …, 16}` (Section 4.2 Step 4, `main.tex:432–439`). -/
def initRound (sbox : DNAWord 4 → DNAWord 4) (K : DNAWord 128) (t : ℕ)
    (st : BioSnowState) : BioSnowState :=
  let t2 := tapT2 st.fsr
  let fsr' := (bioSnowFSRStep bioMul)^[128] st.fsr
  let fsm' := fsmUpdate sbox t2 st.fsm
  let fsm'' :=
    if t = 15 then { fsm' with r1 := bioXorWord fsm'.r1 (keyLowHalf K) }
    else if t = 16 then { fsm' with r1 := bioXorWord fsm'.r1 (keyHighHalf K) }
    else fsm'
  ⟨fsr', fsm''⟩

/-- Running initialization rounds `1, …, r`. -/
def initRounds (sbox : DNAWord 4 → DNAWord 4) (K : DNAWord 128) :
    ℕ → BioSnowState → BioSnowState
  | 0, st => st
  | r + 1, st => initRound sbox K (r + 1) (initRounds sbox K r st)

/-- Full Bio-SNOW Initialization Phase (Section 4.2, `main.tex:414–441`):
load `(K, IV)` into FSR, update FSR `4 * 256 = 1024` times, then run 16 initialization rounds
with key mixing at rounds 15 and 16. -/
def initState (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (K IV : DNAWord 128) : BioSnowState :=
  let fsr0 := (bioSnowFSRStep bioMul)^[1024] (loadFSR K IV)
  initRounds sbox K 16 ⟨fsr0, initFSM⟩

/-- One Keystream Generation step (Section 4.2, `main.tex:442–450`):
reads `(T₁, T₂)`, updates FSR 128 times, updates FSM once, and outputs `Z = R₁' ⊕ T₁`. -/
def keystreamStep (sbox : DNAWord 4 → DNAWord 4) (st : BioSnowState) :
    DNAWord 64 × BioSnowState :=
  let t1 := tapT1 st.fsr
  let t2 := tapT2 st.fsr
  let fsr' := (bioSnowFSRStep bioMul)^[128] st.fsr
  let fsm' := fsmUpdate sbox t2 st.fsm
  (bioXorWord fsm'.r1 t1, ⟨fsr', fsm'⟩)

/-- State after `n` keystream steps from `st`. -/
def keystreamState (sbox : DNAWord 4 → DNAWord 4) (st : BioSnowState) (n : ℕ) : BioSnowState :=
  (fun s ↦ (keystreamStep sbox s).2)^[n] st

/-- The `n`-th 64-quad (128-bit) keystream block `Z_n` generated from `(K, IV)`. -/
def keystreamBlock (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (K IV : DNAWord 128) (n : ℕ) : DNAWord 64 :=
  (keystreamStep sbox (keystreamState sbox (initState sbox initFSM K IV) n)).1

/-- The `idx`-th individual quad `z_idx` of the Bio-SNOW keystream. -/
def keystreamQuad (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (K IV : DNAWord 128) (idx : ℕ) : Nucleotide :=
  keystreamBlock sbox initFSM K IV (idx / 64) ⟨idx % 64, Nat.mod_lt idx (by decide)⟩

/-- Bio-SNOW encryption / decryption on `2 * k`-bit strings (`Cslib.BitString (2 * k)`,
Section 4.2, `main.tex:451–460`): encodes bit pairs into DNA quads, BioXORs with the keystream,
and decodes back to bits. -/
def bioSnowEncryptBits (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (K IV : DNAWord 128) {k : ℕ} (m : BitString (2 * k)) : BitString (2 * k) :=
  let b := encodeBitsToDNA k m
  let c : DNAWord k := fun i ↦ bioXor (b i) (keystreamQuad sbox initFSM K IV i.val)
  (encodeBitsToDNA k).symm c

/-- Symmetry and decryption correctness of Bio-SNOW on bitstrings (`main.tex:451`):
applying `bioSnowEncryptBits` twice with the same `(K, IV)` recovers the exact plaintext `m`. -/
@[simp]
theorem bioSnowEncryptBits_involutive (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (K IV : DNAWord 128) {k : ℕ} (m : BitString (2 * k)) :
    bioSnowEncryptBits sbox initFSM K IV (bioSnowEncryptBits sbox initFSM K IV m) = m := by
  simp only [bioSnowEncryptBits, Equiv.apply_symm_apply]
  have hc :
      (fun i : Fin k ↦
        bioXor (bioXor (encodeBitsToDNA k m i) (keystreamQuad sbox initFSM K IV i.val))
          (keystreamQuad sbox initFSM K IV i.val)) = encodeBitsToDNA k m := by
    funext i
    exact bioXor_cancel_right _ _
  rw [hc, Equiv.symm_apply_apply]

/-- Bio-SNOW packaged as a deterministic `Cslib.Crypto.NonceCipher` with 128-quad keys,
128-quad IV nonces, and `2 * k`-bit messages. -/
def bioSnowNonceCipher (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM) (k : ℕ) :
    NonceCipher (DNAWord 128) (BitString (2 * k)) Unit (BitString (2 * k)) (DNAWord 128) where
  encrypt K m _ IV := bioSnowEncryptBits sbox initFSM K IV m
  decrypt K c _ IV := some (bioSnowEncryptBits sbox initFSM K IV c)

/-- Decryption correctness (`Cslib.Crypto.NonceCipher.Correct`) of Bio-SNOW on bitstrings. -/
theorem bioSnowNonceCipher_correct (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM) (k : ℕ) :
    (bioSnowNonceCipher sbox initFSM k).Correct := by
  intro K m d IV
  simp [bioSnowNonceCipher]

/-! ### Section 5: Word Alignment, Keyspace Size, and RGB Image Encryption -/

/-- Section 5.1 word-size alignment (`main.tex:535`): `x` Bio-SNOW 64-quad (128-bit) blocks carry
the exact same bit capacity as `y = 4 * x` SNOW-3G 32-bit words. -/
theorem bioSnow_word_alignment (x : ℕ) :
    Fintype.card (Fin x → DNAWord 64) = Fintype.card (Fin (4 * x) → BitString 32) := by
  simp only [Fintype.card_fun, Nucleotide.card_eq, Fintype.card_bool, Fintype.card_fin]
  have h4 : (4 : ℕ) ^ 64 = (2 : ℕ) ^ 128 := by norm_num
  rw [h4, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-- Keyspace cardinality of Bio-SNOW (Section 5.2 item 5, `main.tex:579`):
128 DNA quads yield `4 ^ 128` keys. -/
theorem card_bioSnowKey : Fintype.card (DNAWord 128) = 4 ^ 128 := by
  rw [Fintype.card_fun, Nucleotide.card_eq, Fintype.card_fin]

/-- Keyspace cardinality in bits (Section 5.2 item 5, `main.tex:579`): `4 ^ 128 = 2 ^ 256`. -/
theorem card_bioSnowKey_eq_two_pow : Fintype.card (DNAWord 128) = 2 ^ 256 := by
  rw [card_bioSnowKey]
  norm_num

/-- An `H × W` color RGB image whose red, green, and blue pixel intensities (each 8 bits =
4 DNA quads) are stored as `DNAWord 4` (Section 5.3, `main.tex:598`). -/
@[ext]
structure RGBImage (H W : ℕ) where
  /-- Red channel pixel intensities `p_r(x, y)` (4 quads = 8 bits per pixel). -/
  r : Fin H → Fin W → DNAWord 4
  /-- Green channel pixel intensities `p_g(x, y)` (4 quads = 8 bits per pixel). -/
  g : Fin H → Fin W → DNAWord 4
  /-- Blue channel pixel intensities `p_b(x, y)` (4 quads = 8 bits per pixel). -/
  b : Fin H → Fin W → DNAWord 4
  deriving DecidableEq

/-- Disjoint keystream quad index assigned to color channel `ch ∈ Fin 3`, pixel `(x, y)`, and
quad offset `q ∈ Fin 4` (Section 5.3, `main.tex:598`). -/
def imageKeystreamIndex {H W : ℕ} (ch : Fin 3) (x : Fin H) (y : Fin W) (q : Fin 4) : ℕ :=
  4 * (ch.val * (H * W) + x.val * W + y.val) + q.val

/-- No keystream quad position is ever reused across channels, pixels, or quad offsets
(Section 5.3, `main.tex:598`). -/
theorem imageKeystreamIndex_injective (H W : ℕ) :
    Function.Injective (fun t : Fin 3 × Fin H × Fin W × Fin 4 ↦
      imageKeystreamIndex t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  rintro ⟨c₁, x₁, y₁, q₁⟩ ⟨c₂, x₂, y₂, q₂⟩ h
  simp only [imageKeystreamIndex] at h
  have hq : q₁.val = q₂.val := by omega
  have hpix : c₁.val * (H * W) + x₁.val * W + y₁.val =
      c₂.val * (H * W) + x₂.val * W + y₂.val := by omega
  have hy₁ : y₁.val < W := y₁.isLt
  have hy₂ : y₂.val < W := y₂.isLt
  have hxy₁ : x₁.val * W + y₁.val < H * W := by
    have hx : x₁.val + 1 ≤ H := x₁.isLt
    calc
      x₁.val * W + y₁.val < x₁.val * W + W := Nat.add_lt_add_left hy₁ _
      _ = (x₁.val + 1) * W := by ring
      _ ≤ H * W := Nat.mul_le_mul_right W hx
  have hxy₂ : x₂.val * W + y₂.val < H * W := by
    have hx : x₂.val + 1 ≤ H := x₂.isLt
    calc
      x₂.val * W + y₂.val < x₂.val * W + W := Nat.add_lt_add_left hy₂ _
      _ = (x₂.val + 1) * W := by ring
      _ ≤ H * W := Nat.mul_le_mul_right W hx
  have hc : c₁.val = c₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (c₁.val + 1) * (H * W) ≤ c₂.val * (H * W) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (c₂.val + 1) * (H * W) ≤ c₁.val * (H * W) := Nat.mul_le_mul_right _ hgt
      nlinarith
  have hxy : x₁.val * W + y₁.val = x₂.val * W + y₂.val := by
    rw [hc] at hpix
    omega
  have hx : x₁.val = x₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (x₁.val + 1) * W ≤ x₂.val * W := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (x₂.val + 1) * W ≤ x₁.val * W := Nat.mul_le_mul_right _ hgt
      nlinarith
  have hy : y₁.val = y₂.val := by
    rw [hx] at hxy
    omega
  exact Prod.ext (Fin.ext hc) (Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hq)))

/-- Bio-SNOW RGB color image encryption / decryption (Section 5.3, `main.tex:598`):
encrypts every red, green, and blue pixel by BioXORing its 4 quads with 4 consecutive unused
keystream quads. -/
def bioSnowEncryptImage (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (K IV : DNAWord 128) {H W : ℕ} (img : RGBImage H W) : RGBImage H W where
  r x y q := bioXor (img.r x y q) (keystreamQuad sbox initFSM K IV (imageKeystreamIndex 0 x y q))
  g x y q := bioXor (img.g x y q) (keystreamQuad sbox initFSM K IV (imageKeystreamIndex 1 x y q))
  b x y q := bioXor (img.b x y q) (keystreamQuad sbox initFSM K IV (imageKeystreamIndex 2 x y q))

/-- Symmetry and decryption correctness of Bio-SNOW RGB image encryption (`main.tex:598`):
applying the same algorithm to the encrypted image recovers the original RGB image exactly. -/
@[simp]
theorem bioSnowEncryptImage_involutive (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (K IV : DNAWord 128) {H W : ℕ} (img : RGBImage H W) :
    bioSnowEncryptImage sbox initFSM K IV (bioSnowEncryptImage sbox initFSM K IV img) = img := by
  ext x y q <;> simp [bioSnowEncryptImage]

/-- Bio-SNOW RGB image cipher packaged as a `Cslib.Crypto.NonceCipher`. -/
def bioSnowImageNonceCipher (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM) (H W : ℕ) :
    NonceCipher (DNAWord 128) (RGBImage H W) Unit (RGBImage H W) (DNAWord 128) where
  encrypt K img _ IV := bioSnowEncryptImage sbox initFSM K IV img
  decrypt K c _ IV := some (bioSnowEncryptImage sbox initFSM K IV c)

/-- Decryption correctness (`Cslib.Crypto.NonceCipher.Correct`) of Bio-SNOW RGB image encryption. -/
theorem bioSnowImageNonceCipher_correct (sbox : DNAWord 4 → DNAWord 4) (initFSM : BioSnowFSM)
    (H W : ℕ) :
    (bioSnowImageNonceCipher sbox initFSM H W).Correct := by
  intro K img d IV
  simp [bioSnowImageNonceCipher]

/-! ### Section 3.5: Cryptographic Evaluation Metrics (`main.tex:331–370`) -/

/-- Normalized Mean Absolute Error (NMAE, Equation `\eqref{eq:psnr1}`, `main.tex:333`):
`(∑ k, |S k - E k|) / SSize * 100`. -/
noncomputable def nmae {m : ℕ} (S E : Fin m → ℝ) : ℝ :=
  ((∑ k : Fin m, |S k - E k|) / (m : ℝ)) * 100

/-- Evaluation formula for `nmae`. -/
theorem nmae_eq_sum {m : ℕ} (S E : Fin m → ℝ) :
    nmae S E = ((∑ k : Fin m, |S k - E k|) / (m : ℝ)) * 100 := by
  rfl

/-- NMAE is always nonnegative. -/
theorem nmae_nonneg {m : ℕ} (S E : Fin m → ℝ) : 0 ≤ nmae S E := by
  unfold nmae
  have hsum : 0 ≤ ∑ k : Fin m, |S k - E k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  positivity

/-- NMAE vanishes when the two signals are identical. -/
@[simp]
theorem nmae_self {m : ℕ} (S : Fin m → ℝ) : nmae S S = 0 := by
  simp [nmae]

/-- Peak Signal-to-Noise Ratio in decibels (PSNR, Equation `\eqref{eq:psnr2}`, `main.tex:337`):
`10 * log₁₀ (maxVal² / nmaeVal)`. -/
noncomputable def psnr (maxVal nmaeVal : ℝ) : ℝ :=
  10 * Real.logb 10 (maxVal ^ 2 / nmaeVal)

/-- PSNR is monotone decreasing in `nmaeVal` on the positive domain (`0 < maxVal`,
`0 < nmae₁ ≤ nmae₂`). -/
theorem psnr_anti_of_pos {maxVal nmae₁ nmae₂ : ℝ} (hmax : 0 < maxVal)
    (h1 : 0 < nmae₁) (hle : nmae₁ ≤ nmae₂) :
    psnr maxVal nmae₂ ≤ psnr maxVal nmae₁ := by
  unfold psnr
  have h2 : 0 < nmae₂ := lt_of_lt_of_le h1 hle
  have hdiv_pos : 0 < maxVal ^ 2 / nmae₂ := by positivity
  have hdiv_le : maxVal ^ 2 / nmae₂ ≤ maxVal ^ 2 / nmae₁ :=
    div_le_div_of_nonneg_left (sq_nonneg maxVal) h1 hle
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) hdiv_pos hdiv_le) (by norm_num)

/-- Shannon entropy in bits (Equation `\eqref{entropyeq}`, `main.tex:365`):
`-\sum_i P_i \log_2 P_i`, directly recalling `Cslib.Probability.PMF.entropy`. -/
noncomputable abbrev shannonEntropy {α : Type*} [Finite α] (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy p

/-- Shannon entropy is nonnegative (`Cslib.Probability.PMF.entropy_nonneg`). -/
theorem shannonEntropy_nonneg {α : Type*} [Finite α] (p : PMF α) :
    0 ≤ shannonEntropy p :=
  Cslib.Probability.PMF.entropy_nonneg p

/-- Shannon entropy is bounded above by `log₂ |α|` (`Cslib.Probability.PMF.entropy_le_log_card`). -/
theorem shannonEntropy_le_log_card {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α) :=
  Cslib.Probability.PMF.entropy_le_log_card p

/-- A uniform byte distribution on `Fin 256` achieves the maximal Shannon entropy of `8` bits
(benchmark ideal for Section 3.5.2, Table 3, `main.tex:362–378`). -/
theorem shannonEntropy_uniform_byte :
    shannonEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin 256)) = 8 := by
  rw [shannonEntropy, Cslib.Probability.PMF.entropy_uniform]
  have h : ((Fintype.card (Fin 256) : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

end Papers.arxiv_2503_06925
