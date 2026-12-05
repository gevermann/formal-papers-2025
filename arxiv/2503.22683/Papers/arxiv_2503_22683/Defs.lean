module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Sekhar Sanaboina, "A Novel
   Chaos-Based Cryptographic Scrambling Technique to Secure Medical Images", arXiv:2503.22683,
   https://arxiv.org/abs/2503.22683. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Chaos-Based Medical Image Scrambling (`arXiv:2503.22683`)

Core mathematical definitions faithfully formalizing Section III (Equations (1)–(8), Algorithms 1
and 2) and Section IV (Histogram, MSE Equation (9), PSNR Equation (10), Tables 1–3) of
Chandra Sekhar Sanaboina, *A Novel Chaos-Based Cryptographic Scrambling Technique to Secure
Medical Images* (`arXiv:2503.22683`).

## Main definitions

- `Papers.arxiv_2503_22683.GrayImage`: grayscale images of dimensions `H × W` with 8-bit pixel
  intensities in `[0, 255]` (`BitVec 8`).
- `Papers.arxiv_2503_22683.map1Step`, `Papers.arxiv_2503_22683.map1Orbit`: first 2D chaotic
  map (Equation (1)).
- `Papers.arxiv_2503_22683.map2Step`, `Papers.arxiv_2503_22683.map2Orbit`: second 2D chaotic
  map (Equation (2)), together with its sequential update variant `map2SeqStep`.
- `Papers.arxiv_2503_22683.quantizeByte`, `Papers.arxiv_2503_22683.chaoticPerm`: Equation (3)
  byte quantization and stable argsort permutation via `Tuple.sort`.
- `Papers.arxiv_2503_22683.ScrambleKey`, `Papers.arxiv_2503_22683.ChaoticSeed`,
  `Papers.arxiv_2503_22683.deriveKey`: round key schedule and chaotic key derivation.
- `Papers.arxiv_2503_22683.encrypt`, `Papers.arxiv_2503_22683.decrypt`: Algorithms 1 and 2
  (Equations (4)–(8)), parameterized by re-permutation round count `k` (`k = 3` gives Algorithm 1's
  4 total permutations).
- `Papers.arxiv_2503_22683.histogram`, `Papers.arxiv_2503_22683.mse`,
  `Papers.arxiv_2503_22683.psnr`: pixel histogram, Mean Squared Error (Equation (9)), and
  extended-real Peak Signal-to-Noise Ratio (Equation (10)).
-/

public section

namespace Papers.arxiv_2503_22683

/-! ### Grayscale Image Carrier and Column-Major Split/Join Equivalences -/

/-- A grayscale image of height `H` and width `W` with 8-bit pixel intensities in `[0, 255]`
(Section III, Algorithm 1, Step 4, `paper.md:103`). -/
abbrev GrayImage (H W : ℕ) : Type := Fin H × Fin W → BitVec 8

/-- Column-major flattening bijection from 2D pixel coordinates `Fin H × Fin W` to 1D indices
`Fin (H * W)` (Section III, Encryption Process, `paper.md:86`, column-wise ordering). -/
def flattenColEquiv (H W : ℕ) : Fin H × Fin W ≃ Fin (H * W) :=
  ((Equiv.prodComm (Fin H) (Fin W)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm W H))

/-- Split-half index bijection from `Fin (H * W)` to `Fin m ⊕ Fin m` given `H * W = 2 * m`
(Section III, Algorithm 1, Step 2, `paper.md:101`). -/
def splitIndexEquiv {H W m : ℕ} (hHW : H * W = 2 * m) : Fin (H * W) ≃ Fin m ⊕ Fin m :=
  ((finCongr hHW).trans (finCongr (two_mul m))).trans finSumFinEquiv.symm

/-- Combined column-major flatten-and-split bijection `Fin H × Fin W ≃ Fin m ⊕ Fin m`
(Section III, Algorithm 1, Step 2, `paper.md:101`). -/
def flattenSplitEquiv {H W m : ℕ} (hHW : H * W = 2 * m) : Fin H × Fin W ≃ Fin m ⊕ Fin m :=
  (flattenColEquiv H W).trans (splitIndexEquiv hHW)

/-- Convert a 2D grayscale image `P` to a pair of half-length 1D pixel vectors `(P₁, P₂)`
(Section III, Algorithm 1, Step 2, `paper.md:101`). -/
def splitHalf {α : Type*} {H W m : ℕ} (hHW : H * W = 2 * m) (P : Fin H × Fin W → α) :
    (Fin m → α) × (Fin m → α) :=
  (fun i ↦ P ((flattenSplitEquiv hHW).symm (Sum.inl i)),
   fun i ↦ P ((flattenSplitEquiv hHW).symm (Sum.inr i)))

/-- Reassemble two half-length 1D pixel vectors `(C₁, C₂)` into a 2D image via column-major reshape
(Section III, Algorithm 1, Step 9, Equation (6), `paper.md:114-115`). -/
def joinHalf {α : Type*} {H W m : ℕ} (hHW : H * W = 2 * m) (p : (Fin m → α) × (Fin m → α)) :
    Fin H × Fin W → α :=
  fun q ↦ Sum.elim p.1 p.2 (flattenSplitEquiv hHW q)

/-- Splitting followed by joining recovers the original image. -/
@[simp]
theorem joinHalf_splitHalf {α : Type*} {H W m : ℕ} (hHW : H * W = 2 * m)
    (P : Fin H × Fin W → α) :
    joinHalf hHW (splitHalf hHW P) = P := by
  funext q
  simp only [joinHalf, splitHalf]
  cases h : flattenSplitEquiv hHW q with
  | inl i =>
    have hq : (flattenSplitEquiv hHW).symm (Sum.inl i) = q := by
      rw [← h, Equiv.symm_apply_apply]
    simp [hq]
  | inr i =>
    have hq : (flattenSplitEquiv hHW).symm (Sum.inr i) = q := by
      rw [← h, Equiv.symm_apply_apply]
    simp [hq]

/-- Joining followed by splitting recovers the pair of half-vectors. -/
@[simp]
theorem splitHalf_joinHalf {α : Type*} {H W m : ℕ} (hHW : H * W = 2 * m)
    (p : (Fin m → α) × (Fin m → α)) :
    splitHalf hHW (joinHalf hHW p) = p := by
  rcases p with ⟨p₁, p₂⟩
  ext i <;> simp [splitHalf, joinHalf]

/-- Evaluation of `joinHalf` on a pixel coordinate `q`. -/
theorem joinHalf_apply {α : Type*} {H W m : ℕ} (hHW : H * W = 2 * m)
    (p : (Fin m → α) × (Fin m → α)) (q : Fin H × Fin W) :
    joinHalf hHW p q = Sum.elim p.1 p.2 (flattenSplitEquiv hHW q) := by
  rfl

/-- First half of `splitHalf` evaluated at `i`. -/
theorem splitHalf_fst_apply {α : Type*} {H W m : ℕ} (hHW : H * W = 2 * m)
    (P : Fin H × Fin W → α) (i : Fin m) :
    (splitHalf hHW P).1 i = P ((flattenSplitEquiv hHW).symm (Sum.inl i)) := by
  rfl

/-- Second half of `splitHalf` evaluated at `i`. -/
theorem splitHalf_snd_apply {α : Type*} {H W m : ℕ} (hHW : H * W = 2 * m)
    (P : Fin H × Fin W → α) (i : Fin m) :
    (splitHalf hHW P).2 i = P ((flattenSplitEquiv hHW).symm (Sum.inr i)) := by
  rfl

/-! ### The Two 2D Chaotic Maps (Section III, Equations (1) and (2)) -/

/-- One iteration of the first 2D discrete chaotic map (Section III, Equation (1),
`paper.md:67-68`): `x_{n+1} = sin x_n + cos y_n`, `y_{n+1} = y_n - r * tanh x_n`. -/
noncomputable def map1Step (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin p.1 + Real.cos p.2, p.2 - r * Real.tanh p.1)

/-- The `n`-th iterate `(x_n, y_n)` of the first 2D chaotic map (Equation (1)) from initial state
`p₀ = (x₀, y₀)`. -/
noncomputable def map1Orbit (r : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (map1Step r)^[n] p₀

/-- First coordinate of `map1Step`. -/
@[simp]
theorem map1Step_fst (r : ℝ) (p : ℝ × ℝ) :
    (map1Step r p).1 = Real.sin p.1 + Real.cos p.2 := by
  rfl

/-- Second coordinate of `map1Step`. -/
@[simp]
theorem map1Step_snd (r : ℝ) (p : ℝ × ℝ) :
    (map1Step r p).2 = p.2 - r * Real.tanh p.1 := by
  rfl

/-- Base case of `map1Orbit`. -/
@[simp]
theorem map1Orbit_zero (r : ℝ) (p₀ : ℝ × ℝ) : map1Orbit r p₀ 0 = p₀ := by
  rfl

/-- Recursive step of `map1Orbit`. -/
@[simp]
theorem map1Orbit_succ (r : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) :
    map1Orbit r p₀ (n + 1) = map1Step r (map1Orbit r p₀ n) := by
  exact Function.iterate_succ_apply' (map1Step r) n p₀

/-- One iteration of the second 2D discrete chaotic map (Section III, Equation (2),
`paper.md:69-70`): `x_{n+1} = x_n + y_n^2 - a * r`, `y_{n+1} = b * x_n^2`. -/
def map2Step (a b r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2 ^ 2 - a * r, b * p.1 ^ 2)

/-- The `n`-th iterate `(x_n, y_n)` of the second 2D chaotic map (Equation (2)) from initial state
`p₀ = (x₀, y₀)`. -/
def map2Orbit (a b r : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (map2Step a b r)^[n] p₀

/-- First coordinate of `map2Step`. -/
@[simp]
theorem map2Step_fst (a b r : ℝ) (p : ℝ × ℝ) :
    (map2Step a b r p).1 = p.1 + p.2 ^ 2 - a * r := by
  rfl

/-- Second coordinate of `map2Step`. -/
@[simp]
theorem map2Step_snd (a b r : ℝ) (p : ℝ × ℝ) :
    (map2Step a b r p).2 = b * p.1 ^ 2 := by
  rfl

/-- Base case of `map2Orbit`. -/
@[simp]
theorem map2Orbit_zero (a b r : ℝ) (p₀ : ℝ × ℝ) : map2Orbit a b r p₀ 0 = p₀ := by
  rfl

/-- Recursive step of `map2Orbit`. -/
@[simp]
theorem map2Orbit_succ (a b r : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) :
    map2Orbit a b r p₀ (n + 1) = map2Step a b r (map2Orbit a b r p₀ n) := by
  exact Function.iterate_succ_apply' (map2Step a b r) n p₀

/-- Sequential (Gauss–Seidel) update variant of Equation (2) where `y_{n+1} = b * x_n^2` is
computed first and substituted into `x_{n+1} = x_n + y_{n+1}^2 - a * r`. -/
def map2SeqStep (a b r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y' := b * p.1 ^ 2
  (p.1 + y' ^ 2 - a * r, y')

/-- The `n`-th iterate of the sequential variant `map2SeqStep`. -/
def map2SeqOrbit (a b r : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (map2SeqStep a b r)^[n] p₀

/-- First coordinate of `map2SeqStep`. -/
@[simp]
theorem map2SeqStep_fst (a b r : ℝ) (p : ℝ × ℝ) :
    (map2SeqStep a b r p).1 = p.1 + (b * p.1 ^ 2) ^ 2 - a * r := by
  rfl

/-- Second coordinate of `map2SeqStep`. -/
@[simp]
theorem map2SeqStep_snd (a b r : ℝ) (p : ℝ × ℝ) :
    (map2SeqStep a b r p).2 = b * p.1 ^ 2 := by
  rfl

/-- Base case of `map2SeqOrbit`. -/
@[simp]
theorem map2SeqOrbit_zero (a b r : ℝ) (p₀ : ℝ × ℝ) : map2SeqOrbit a b r p₀ 0 = p₀ := by
  rfl

/-- Recursive step of `map2SeqOrbit`. -/
@[simp]
theorem map2SeqOrbit_succ (a b r : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) :
    map2SeqOrbit a b r p₀ (n + 1) = map2SeqStep a b r (map2SeqOrbit a b r p₀ n) := by
  exact Function.iterate_succ_apply' (map2SeqStep a b r) n p₀

/-! ### Quantization (Equation (3)) and Chaotic Key Derivation -/

/-- Byte quantization rule from Section III, Algorithm 1, Step 4, Equation (3) (`paper.md:104`):
`P(t) = mod(round(10^12 * P(t)), 256)` represented as an 8-bit vector in `[0, 255]`. -/
noncomputable def quantizeByte (z : ℝ) : BitVec 8 :=
  BitVec.ofNat 8 ((round ((10 : ℝ) ^ 12 * z) % 256).toNat)

/-- Underlying integer remainder formula for `quantizeByte`. -/
theorem quantizeByte_toNat (z : ℝ) :
    (quantizeByte z).toNat = (round ((10 : ℝ) ^ 12 * z) % 256).toNat := by
  have hnonneg : 0 ≤ round ((10 : ℝ) ^ 12 * z) % 256 :=
    Int.emod_nonneg _ (by decide)
  have hlt : round ((10 : ℝ) ^ 12 * z) % 256 < 256 :=
    Int.emod_lt_of_pos _ (by decide)
  have hnat : (round ((10 : ℝ) ^ 12 * z) % 256).toNat < 256 := by
    omega
  simp only [quantizeByte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hnat

/-- Stable argsort permutation `Equiv.Perm (Fin m)` induced by a real-valued chaotic vector
(Section III, Algorithm 1, Steps 6 & 8, Equation (5), `paper.md:110-113`), using Mathlib's
`Tuple.sort`. -/
noncomputable def chaoticPerm {m : ℕ} (v : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort v

/-- Pulling back `v` along `chaoticPerm v` produces a monotone sorted sequence. -/
theorem monotone_comp_chaoticPerm {m : ℕ} (v : Fin m → ℝ) :
    Monotone (v ∘ chaoticPerm v) := by
  exact Tuple.monotone_sort v

/-- Seed parameters for the two 2D chaotic maps (Section III, Equations (1)–(2), and Section IV,
`paper.md:159`). -/
@[ext]
structure ChaoticSeed where
  /-- Control parameter `r` of Map 1 (Equation (1)). -/
  r₁ : ℝ
  /-- Control parameter `a` of Map 2 (Equation (2)). -/
  a : ℝ
  /-- Control parameter `b` of Map 2 (Equation (2)). -/
  b : ℝ
  /-- Control parameter `r` of Map 2 (Equation (2)). -/
  r₂ : ℝ
  /-- Initial `x₀` coordinate of Map 1. -/
  x₀₁ : ℝ
  /-- Initial `y₀` coordinate of Map 1. -/
  y₀₁ : ℝ
  /-- Initial `x₀` coordinate of Map 2. -/
  x₀₂ : ℝ
  /-- Initial `y₀` coordinate of Map 2. -/
  y₀₂ : ℝ

/-- The concrete control parameters and initial conditions reported in Section IV (`paper.md:159`):
`r₁ = 17.0`, `a = 0.5`, `b = 0.3`, `r₂ = 2.35`, `x₀ = y₀ = 0.1`. -/
noncomputable def paperChaoticSeed : ChaoticSeed where
  r₁ := 17
  a := 1 / 2
  b := 3 / 10
  r₂ := 47 / 20
  x₀₁ := 1 / 10
  y₀₁ := 1 / 10
  x₀₂ := 1 / 10
  y₀₂ := 1 / 10

/-- Control parameter `r₁ = 17` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_r₁ : paperChaoticSeed.r₁ = 17 := by rfl

/-- Control parameter `a = 1/2` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_a : paperChaoticSeed.a = 1 / 2 := by rfl

/-- Control parameter `b = 3/10` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_b : paperChaoticSeed.b = 3 / 10 := by rfl

/-- Control parameter `r₂ = 47/20` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_r₂ : paperChaoticSeed.r₂ = 47 / 20 := by rfl

/-- Initial `x₀₁ = 1/10` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_x₀₁ : paperChaoticSeed.x₀₁ = 1 / 10 := by rfl

/-- Initial `y₀₁ = 1/10` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_y₀₁ : paperChaoticSeed.y₀₁ = 1 / 10 := by rfl

/-- Initial `x₀₂ = 1/10` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_x₀₂ : paperChaoticSeed.x₀₂ = 1 / 10 := by rfl

/-- Initial `y₀₂ = 1/10` of `paperChaoticSeed`. -/
@[simp]
theorem paperChaoticSeed_y₀₂ : paperChaoticSeed.y₀₂ = 1 / 10 := by rfl

/-- Derived round key schedule for half-size `m` and `k` second-stage re-permutation rounds
(Section III, Algorithms 1 and 2, `paper.md:98-144`; `k = 3` gives Algorithm 1's 4 total
permutations). -/
@[ext]
structure ScrambleKey (m k : ℕ) where
  /-- First-stage diffusion mask for left half `P₁` (Algorithm 1, Step 5). -/
  mask1₁ : Fin m → BitVec 8
  /-- First-stage diffusion mask for right half `P₂` (Algorithm 1, Step 5). -/
  mask2₁ : Fin m → BitVec 8
  /-- First-stage permutation for left half `P₁` from 1st vector of Map 1 (Step 6). -/
  perm1₁ : Equiv.Perm (Fin m)
  /-- First-stage permutation for right half `P₂` from 1st vector of Map 2 (Step 6). -/
  perm2₁ : Equiv.Perm (Fin m)
  /-- Second-stage diffusion mask for swapped first half (Algorithm 1, Step 7). -/
  mask1₂ : Fin m → BitVec 8
  /-- Second-stage diffusion mask for swapped second half (Algorithm 1, Step 7). -/
  mask2₂ : Fin m → BitVec 8
  /-- `k` second-stage re-permutations for first half from 2nd vector of Map 1 (Step 8). -/
  reperm1 : Fin k → Equiv.Perm (Fin m)
  /-- `k` second-stage re-permutations for second half from 2nd vector of Map 2 (Step 8). -/
  reperm2 : Fin k → Equiv.Perm (Fin m)

/-- Derive a `ScrambleKey m k` from a `ChaoticSeed` by iterating Equations (1) and (2),
quantizing byte masks via Equation (3) (`quantizeByte`), and extracting index permutations via
`chaoticPerm` (`Tuple.sort`). -/
noncomputable def deriveKey (m k : ℕ) (seed : ChaoticSeed) : ScrambleKey m k where
  mask1₁ := fun i ↦
    quantizeByte (map1Orbit seed.r₁ (seed.x₀₁, seed.y₀₁) (i.val + 1)).1
  mask2₁ := fun i ↦
    quantizeByte (map2Orbit seed.a seed.b seed.r₂ (seed.x₀₂, seed.y₀₂) (i.val + 1)).1
  perm1₁ := chaoticPerm
    (fun i : Fin m ↦ (map1Orbit seed.r₁ (seed.x₀₁, seed.y₀₁) (i.val + 1)).1)
  perm2₁ := chaoticPerm
    (fun i : Fin m ↦ (map2Orbit seed.a seed.b seed.r₂ (seed.x₀₂, seed.y₀₂) (i.val + 1)).1)
  mask1₂ := fun i ↦
    quantizeByte (map1Orbit seed.r₁ (seed.x₀₁, seed.y₀₁) (i.val + 1)).2
  mask2₂ := fun i ↦
    quantizeByte (map2Orbit seed.a seed.b seed.r₂ (seed.x₀₂, seed.y₀₂) (i.val + 1)).2
  reperm1 := fun j ↦ chaoticPerm
    (fun i : Fin m ↦
      (map1Orbit seed.r₁ (seed.x₀₁, seed.y₀₁) (j.val * m + i.val + 1)).2)
  reperm2 := fun j ↦ chaoticPerm
    (fun i : Fin m ↦
      (map2Orbit seed.a seed.b seed.r₂ (seed.x₀₂, seed.y₀₂) (j.val * m + i.val + 1)).2)

/-! ### Encryption (Algorithm 1, Eqs. (4)–(6)) and Decryption (Algorithm 2, Eqs. (7)–(8)) -/

/-- Pointwise bitwise XOR diffusion `D_i = P_i ⊕ K_i` (Equations (4) and (8),
`paper.md:109, 137`). -/
def diffuse {m : ℕ} (k v : Fin m → BitVec 8) : Fin m → BitVec 8 :=
  fun i ↦ v i ^^^ k i

/-- Evaluation of `diffuse` at index `i`. -/
theorem diffuse_apply {m : ℕ} (k v : Fin m → BitVec 8) (i : Fin m) :
    diffuse k v i = v i ^^^ k i := by
  rfl

/-- Pointwise XOR diffusion is an involution: `diffuse k (diffuse k v) = v`. -/
@[simp]
theorem diffuse_diffuse {m : ℕ} (k v : Fin m → BitVec 8) :
    diffuse k (diffuse k v) = v := by
  funext i
  simp [diffuse, BitVec.xor_assoc]

/-- Forward permutation `p_i = D_i(K_i)` applied to a vector (Equation (5), `paper.md:111`). -/
def permuteVec {α : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m → α) : Fin m → α :=
  fun i ↦ v (π i)

/-- Inverse permutation `D_i(K_i) = c_i`, i.e., `D_i = c_i ∘ K_i⁻¹` (Equation (7),
`paper.md:134`). -/
def invPermuteVec {α : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m → α) : Fin m → α :=
  fun i ↦ v (π.symm i)

/-- Evaluation of `permuteVec`. -/
theorem permuteVec_apply {α : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m → α)
    (i : Fin m) :
    permuteVec π v i = v (π i) := by
  rfl

/-- Evaluation of `invPermuteVec`. -/
theorem invPermuteVec_apply {α : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m → α)
    (i : Fin m) :
    invPermuteVec π v i = v (π.symm i) := by
  rfl

/-- Inverse permutation cancels forward permutation. -/
@[simp]
theorem invPermuteVec_permuteVec {α : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    invPermuteVec π (permuteVec π v) = v := by
  funext i
  simp [invPermuteVec, permuteVec]

/-- Forward permutation cancels inverse permutation. -/
@[simp]
theorem permuteVec_invPermuteVec {α : Type*} {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m → α) :
    permuteVec π (invPermuteVec π v) = v := by
  funext i
  simp [invPermuteVec, permuteVec]

/-- Iterated composition of `k` permutations applied in order `0, 1, ..., k - 1`
(Algorithm 1, Step 8, `paper.md:113`). -/
def repermuteVec {α : Type*} {m : ℕ} :
    {k : ℕ} → (Fin k → Equiv.Perm (Fin m)) → (Fin m → α) → (Fin m → α)
  | 0, _, v => v
  | _ + 1, πs, v => repermuteVec (fun i ↦ πs i.succ) (permuteVec (πs 0) v)

/-- Inverse of `repermuteVec`, undoing the `k` permutations in reverse order
(Algorithm 2, Step 3, `paper.md:133-134`). -/
def invRepermuteVec {α : Type*} {m : ℕ} :
    {k : ℕ} → (Fin k → Equiv.Perm (Fin m)) → (Fin m → α) → (Fin m → α)
  | 0, _, v => v
  | _ + 1, πs, v => invPermuteVec (πs 0) (invRepermuteVec (fun i ↦ πs i.succ) v)

/-- Single collapsed permutation equivalent to `repermuteVec πs`. -/
def composePerms {m : ℕ} : {k : ℕ} → (Fin k → Equiv.Perm (Fin m)) → Equiv.Perm (Fin m)
  | 0, _ => Equiv.refl (Fin m)
  | _ + 1, πs => (composePerms (fun i ↦ πs i.succ)).trans (πs 0)

/-- Base case of `repermuteVec`. -/
@[simp]
theorem repermuteVec_zero {α : Type*} {m : ℕ} (πs : Fin 0 → Equiv.Perm (Fin m)) (v : Fin m → α) :
    repermuteVec πs v = v := by
  rfl

/-- Base case of `invRepermuteVec`. -/
@[simp]
theorem invRepermuteVec_zero {α : Type*} {m : ℕ} (πs : Fin 0 → Equiv.Perm (Fin m))
    (v : Fin m → α) :
    invRepermuteVec πs v = v := by
  rfl

/-- Base case of `composePerms`. -/
@[simp]
theorem composePerms_zero {m : ℕ} (πs : Fin 0 → Equiv.Perm (Fin m)) :
    composePerms πs = Equiv.refl (Fin m) := by
  rfl

/-- `repermuteVec πs` equals a single `permuteVec (composePerms πs)`. -/
theorem repermuteVec_eq_permuteVec {α : Type*} {m : ℕ} :
    ∀ {k : ℕ} (πs : Fin k → Equiv.Perm (Fin m)) (v : Fin m → α),
      repermuteVec πs v = permuteVec (composePerms πs) v
  | 0, _, _ => by rfl
  | _ + 1, πs, v => by
    rw [repermuteVec, repermuteVec_eq_permuteVec (fun i ↦ πs i.succ) (permuteVec (πs 0) v)]
    funext i
    simp [composePerms, permuteVec]

/-- `invRepermuteVec πs` is a left inverse of `repermuteVec πs`. -/
@[simp]
theorem invRepermuteVec_repermuteVec {α : Type*} {m : ℕ} :
    ∀ {k : ℕ} (πs : Fin k → Equiv.Perm (Fin m)) (v : Fin m → α),
      invRepermuteVec πs (repermuteVec πs v) = v
  | 0, _, _ => by rfl
  | _ + 1, πs, v => by
    rw [repermuteVec, invRepermuteVec, invRepermuteVec_repermuteVec, invPermuteVec_permuteVec]

/-- `invRepermuteVec πs` is a right inverse of `repermuteVec πs`. -/
@[simp]
theorem repermuteVec_invRepermuteVec {α : Type*} {m : ℕ} :
    ∀ {k : ℕ} (πs : Fin k → Equiv.Perm (Fin m)) (v : Fin m → α),
      repermuteVec πs (invRepermuteVec πs v) = v
  | 0, _, _ => by rfl
  | _ + 1, πs, v => by
    rw [invRepermuteVec, repermuteVec, permuteVec_invPermuteVec, repermuteVec_invRepermuteVec]

/-- Full encryption pipeline of Algorithm 1 (Section III, Steps 1–9, Equations (4)–(6),
`paper.md:98-116`):
1. Flatten column-major and split into halves `(P₁, P₂)` (Step 2).
2. Diffuse with `(mask1₁, mask2₁)` via XOR (Step 5, Eq. (4)).
3. Permute with `(perm1₁, perm2₁)` (Step 6, Eq. (5)).
4. Swap halves and diffuse with `(mask1₂, mask2₂)` via XOR (Step 7, Eq. (4)).
5. Re-permute `k` times (`k = 3` in Algorithm 1) with `(reperm1, reperm2)` (Step 8, Eq. (5)).
6. Join halves and reshape to `H × W` (Step 9, Eq. (6)). -/
def encrypt {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) : GrayImage H W :=
  let splits := splitHalf hHW P
  let d1 := diffuse key.mask1₁ splits.1
  let d2 := diffuse key.mask2₁ splits.2
  let q1 := permuteVec key.perm1₁ d1
  let q2 := permuteVec key.perm2₁ d2
  let s1 := diffuse key.mask1₂ q2
  let s2 := diffuse key.mask2₂ q1
  let c1 := repermuteVec key.reperm1 s1
  let c2 := repermuteVec key.reperm2 s2
  joinHalf hHW (c1, c2)

/-- Full decryption pipeline of Algorithm 2 (Section III, Steps 1–9, Equations (7)–(8),
`paper.md:129-144`), inverting every step of `encrypt` in reverse order. -/
def decrypt {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (C : GrayImage H W) : GrayImage H W :=
  let splits := splitHalf hHW C
  let s1 := invRepermuteVec key.reperm1 splits.1
  let s2 := invRepermuteVec key.reperm2 splits.2
  let q2 := diffuse key.mask1₂ s1
  let q1 := diffuse key.mask2₂ s2
  let d1 := invPermuteVec key.perm1₁ q1
  let d2 := invPermuteVec key.perm2₁ q2
  let p1 := diffuse key.mask1₁ d1
  let p2 := diffuse key.mask2₁ d2
  joinHalf hHW (p1, p2)

/-- Paper's default 4-permutation encryption (`1` first-stage + `3` second-stage permutations,
Algorithm 1 Step 8 & Table 1, `paper.md:113, 211-215`). -/
def encrypt4 {H W m : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m 3)
    (P : GrayImage H W) : GrayImage H W :=
  encrypt hHW key P

/-- Paper's default 4-permutation decryption (Algorithm 2 & Table 1,
`paper.md:129-144, 214-215`). -/
def decrypt4 {H W m : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m 3)
    (C : GrayImage H W) : GrayImage H W :=
  decrypt hHW key C

/-- Explicit expansion of `encrypt` in terms of `joinHalf`, `repermuteVec`, `diffuse`,
`permuteVec`, and `splitHalf`. -/
theorem encrypt_eq {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) :
    encrypt hHW key P =
      joinHalf hHW
        (repermuteVec key.reperm1
          (diffuse key.mask1₂ (permuteVec key.perm2₁ (diffuse key.mask2₁ (splitHalf hHW P).2))),
         repermuteVec key.reperm2
          (diffuse key.mask2₂ (permuteVec key.perm1₁ (diffuse key.mask1₁ (splitHalf hHW P).1)))) :=
  by rfl

/-- Explicit expansion of `decrypt`. -/
theorem decrypt_eq {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (C : GrayImage H W) :
    decrypt hHW key C =
      joinHalf hHW
        (diffuse key.mask1₁
          (invPermuteVec key.perm1₁ (diffuse key.mask2₂ (invRepermuteVec key.reperm2
            (splitHalf hHW C).2))),
         diffuse key.mask2₁
          (invPermuteVec key.perm2₁ (diffuse key.mask1₂ (invRepermuteVec key.reperm1
            (splitHalf hHW C).1)))) := by
  rfl

/-- `encrypt4` is `encrypt` with `k = 3`. -/
@[simp]
theorem encrypt4_eq {H W m : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m 3)
    (P : GrayImage H W) :
    encrypt4 hHW key P = encrypt hHW key P := by
  rfl

/-- `decrypt4` is `decrypt` with `k = 3`. -/
@[simp]
theorem decrypt4_eq {H W m : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m 3)
    (C : GrayImage H W) :
    decrypt4 hHW key C = decrypt hHW key C := by
  rfl

/-! ### Histogram, MSE (Equation (9)), and PSNR (Equation (10)) -/

/-- Intensity histogram of a grayscale image `I`, counting the number of pixels with intensity `v`
(Section IV, Histogram Analysis, `paper.md:165-168`). -/
def histogram {H W : ℕ} (I : GrayImage H W) (v : BitVec 8) : ℕ :=
  (Finset.univ.filter (fun p : Fin H × Fin W ↦ I p = v)).card

/-- Mean Squared Error between two `H × W` grayscale images (Section IV, Equation (9),
`paper.md:199`): `MSE = (1 / (H * W)) * ∑_{i,j} (I₁(i,j) - I₂(i,j))^2`. -/
noncomputable def mse {H W : ℕ} (I₁ I₂ : GrayImage H W) : ℝ :=
  (∑ p : Fin H × Fin W, (((I₁ p).toNat : ℝ) - ((I₂ p).toNat : ℝ)) ^ 2) / ((H * W : ℕ) : ℝ)

/-- Peak Signal-to-Noise Ratio in decibels with `R = 255` valued in `EReal` so exact recovery
(`MSE = 0`) yields `⊤` (`∞`), matching Section IV, Equation (10) and Table 1
(`paper.md:206, 215`). -/
noncomputable def psnr {H W : ℕ} (I₁ I₂ : GrayImage H W) : EReal :=
  if mse I₁ I₂ = 0 then ⊤
  else ((10 * Real.logb 10 ((255 : ℝ) ^ 2 / mse I₁ I₂) : ℝ) : EReal)

/-- Evaluating `histogram` as a filtered cardinality. -/
theorem histogram_eq_card {H W : ℕ} (I : GrayImage H W) (v : BitVec 8) :
    histogram I v = (Finset.univ.filter (fun p : Fin H × Fin W ↦ I p = v)).card := by
  rfl

/-- Evaluating `mse` as the normalized sum of squared pixel intensity differences. -/
theorem mse_eq_div {H W : ℕ} (I₁ I₂ : GrayImage H W) :
    mse I₁ I₂ =
      (∑ p : Fin H × Fin W, (((I₁ p).toNat : ℝ) - ((I₂ p).toNat : ℝ)) ^ 2) / ((H * W : ℕ) : ℝ) :=
  by rfl

/-- When `mse I₁ I₂ = 0`, `psnr I₁ I₂ = ⊤`. -/
theorem psnr_of_mse_eq_zero {H W : ℕ} {I₁ I₂ : GrayImage H W} (h : mse I₁ I₂ = 0) :
    psnr I₁ I₂ = ⊤ := by
  simp [psnr, h]

/-- When `mse I₁ I₂ ≠ 0`, `psnr I₁ I₂` equals the real value `10 * log₁₀(255² / MSE)`. -/
theorem psnr_of_mse_ne_zero {H W : ℕ} {I₁ I₂ : GrayImage H W} (h : mse I₁ I₂ ≠ 0) :
    psnr I₁ I₂ = ((10 * Real.logb 10 ((255 : ℝ) ^ 2 / mse I₁ I₂) : ℝ) : EReal) := by
  simp [psnr, h]

end Papers.arxiv_2503_22683
