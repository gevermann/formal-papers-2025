module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tang, "Image Encryption Scheme Based
   on Hyper-Chaotic Map and Self-Adaptive Diffusion", arXiv:2509.06754,
   https://arxiv.org/abs/2509.06754. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Core Definitions for `arXiv:2509.06754`

Core mathematical definitions for Yiqi Tang, *"Image Encryption Scheme Based on Hyper-Chaotic Map
and Self-Adaptive Diffusion"* (`arXiv:2509.06754`), formalized under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2509_06754.Image`, `GrayImage`, `RGBImage`: grayscale and RGB image matrices
  (with 8-bit grayscale pixels modeled by `Cslib.Crypto.Byte = Fin (2 ^ 8)`).
- `rastrigin`, `rastrigin2D`, `ackley`, `ackley2D`: Rastrigin and Ackley benchmark functions
  (`main.tex`, Section 2.1.1, Eqs. (1)–(4)).
- `raUnwrappedX`, `raUnwrappedY`, `raMap`, `raOrbit`, `raSequence`: the 2D-RA hyper-chaotic map
  and its interleaved chaotic sequence (`main.tex`, Section 2.1.2, Eq. (5), and Section 4.2).
- `predNat`, `predIdx`, `radialKey`, `radialOrder`, `freqOrder`, `diffusionStepPerm`,
  `adaptiveDiffuse`, `adaptiveUndiffuse`: self-adaptive diffusion order, radial placement
  bijection, chaotic-sequence frequency initialization, and forward/inverse diffusion
  (`main.tex`, Section 3).
- `imageToBytes`, `word32OfBytesBE`, `splitHashWords`, `KeyParams`, `deriveKeyParams`,
  `deriveImageKey`: SHA-256 key generation via `Cslib.Crypto.SHA2.sha256` and 32-bit XOR parameter
  extraction (`main.tex`, Section 4.2).
- `rankingPerm`, `confusionPerm`, `confuse`, `unconfuse`, `encryptWithKey`, `decryptWithKey`,
  `encryptImage`, `encryptRGBWithKey`, `decryptRGBWithKey`: stable-ranking confusion, full
  encryption/decryption pipeline, and RGB extension (`main.tex`, Sections 4 and 7).
-/

public section

namespace Papers.arxiv_2509_06754

open Cslib.Crypto Cslib.Crypto.SHA2

/-! ### 1. Images and Canonical Test Patterns -/

/-- An `M × N` grayscale image with `L` discrete intensity levels `Fin L`. -/
abbrev Image (M N L : ℕ) := Fin M → Fin N → Fin L

/-- An `M × N` 8-bit grayscale image (`L = 256`), using `Cslib.Crypto.Byte = Fin (2 ^ 8)`. -/
abbrev GrayImage (M N : ℕ) := Image M N (2 ^ 8)

/-- An `M × N` 3-channel (RGB) color image with `L` intensity levels per channel. -/
abbrev RGBImage (M N L : ℕ) := Fin 3 → Image M N L

/-- A constant `M × N` image with every pixel equal to `c`. -/
def constImage (M N : ℕ) {L : ℕ} (c : Fin L) : Image M N L :=
  fun _ _ ↦ c

/-- Pointwise evaluation of a constant image. -/
theorem constImage_apply (M N : ℕ) {L : ℕ} (c : Fin L) (i : Fin M) (j : Fin N) :
    constImage M N c i j = c := by
  rfl

/-- An `M × N` extreme chessboard image alternating between `0` and `L - 1` according to the
parity of `i + j` (`main.tex`, Section 6.2.2). -/
def chessboardImage (M N L : ℕ) [NeZero L] : Image M N L :=
  fun i j ↦
    if (i.val + j.val) % 2 = 0 then ⟨0, NeZero.pos L⟩
    else ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩

/-- Even-parity pixels of `chessboardImage` take value `0`. -/
theorem chessboardImage_apply_even (M N L : ℕ) [NeZero L] (i : Fin M) (j : Fin N)
    (h : (i.val + j.val) % 2 = 0) :
    chessboardImage M N L i j = ⟨0, NeZero.pos L⟩ := by
  simp [chessboardImage, h]

/-- Odd-parity pixels of `chessboardImage` take value `L - 1`. -/
theorem chessboardImage_apply_odd (M N L : ℕ) [NeZero L] (i : Fin M) (j : Fin N)
    (h : (i.val + j.val) % 2 ≠ 0) :
    chessboardImage M N L i j = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
  simp [chessboardImage, h]

/-- Flatten an `M × N` image into a linear row-major pixel array of length `M * N`. -/
def imageToLinear {M N L : ℕ} (img : Image M N L) : Fin (M * N) → Fin L :=
  fun k ↦ let p := finProdFinEquiv.symm k; img p.1 p.2

/-- Reshape a row-major pixel array of length `M * N` back into an `M × N` image. -/
def linearToImage {M N L : ℕ} (v : Fin (M * N) → Fin L) : Image M N L :=
  fun i j ↦ v (finProdFinEquiv (i, j))

/-- Pointwise evaluation of `imageToLinear`. -/
theorem imageToLinear_apply {M N L : ℕ} (img : Image M N L) (k : Fin (M * N)) :
    imageToLinear img k = img (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Pointwise evaluation of `linearToImage`. -/
theorem linearToImage_apply {M N L : ℕ} (v : Fin (M * N) → Fin L) (i : Fin M) (j : Fin N) :
    linearToImage v i j = v (finProdFinEquiv (i, j)) := by
  rfl

/-- Reshaping a flattened image recovers the original image. -/
@[simp]
theorem linearToImage_imageToLinear {M N L : ℕ} (img : Image M N L) :
    linearToImage (imageToLinear img) = img := by
  funext i j
  rw [linearToImage_apply, imageToLinear_apply, Equiv.symm_apply_apply]

/-- Flattening a reshaped array recovers the original array. -/
@[simp]
theorem imageToLinear_linearToImage {M N L : ℕ} (v : Fin (M * N) → Fin L) :
    imageToLinear (linearToImage v) = v := by
  funext k
  rw [imageToLinear_apply, linearToImage_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Occurrence count (histogram) of grayscale level `g` in a linear pixel array `v`. -/
def linearHistogram {n L : ℕ} (v : Fin n → Fin L) (g : Fin L) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ v k = g).card

/-- Occurrence count (histogram) of grayscale level `g` in an `M × N` image `img`. -/
def imageHistogram {M N L : ℕ} (img : Image M N L) (g : Fin L) : ℕ :=
  (Finset.univ.filter fun p : Fin M × Fin N ↦ img p.1 p.2 = g).card

/-- Evaluation of `linearHistogram` as a filtered cardinality. -/
theorem linearHistogram_eq {n L : ℕ} (v : Fin n → Fin L) (g : Fin L) :
    linearHistogram v g = (Finset.univ.filter fun k : Fin n ↦ v k = g).card := by
  rfl

/-- Evaluation of `imageHistogram` as a filtered cardinality. -/
theorem imageHistogram_eq {M N L : ℕ} (img : Image M N L) (g : Fin L) :
    imageHistogram img g = (Finset.univ.filter fun p : Fin M × Fin N ↦ img p.1 p.2 = g).card := by
  rfl

/-- The 2D image histogram equals the histogram of its row-major flattening. -/
theorem imageHistogram_eq_linearHistogram {M N L : ℕ} (img : Image M N L) (g : Fin L) :
    imageHistogram img g = linearHistogram (imageToLinear img) g := by
  rw [imageHistogram_eq, linearHistogram_eq]
  refine Finset.card_bij (fun p _ ↦ finProdFinEquiv p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by rw [imageToLinear_apply, Equiv.symm_apply_apply]; exact hp.2⟩
  · intro p₁ _ p₂ _ h
    exact finProdFinEquiv.injective h
  · intro k hk
    rw [Finset.mem_filter] at hk
    refine ⟨finProdFinEquiv.symm k, ?_, finProdFinEquiv.apply_symm_apply k⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [imageToLinear_apply] at hk; exact hk.2⟩

/-! ### 2. Rastrigin, Ackley, and 2D-RA Hyper-Chaotic Map (Section 2.1) -/

/-- The `n`-dimensional Rastrigin benchmark function (`main.tex`, Eq. (1)). -/
noncomputable def rastrigin {n : ℕ} (A : ℝ) (x : Fin n → ℝ) : ℝ :=
  A * (n : ℝ) + ∑ i : Fin n, ((x i) ^ 2 - A * Real.cos (2 * Real.pi * x i))

/-- The 2-dimensional Rastrigin benchmark function (`main.tex`, Eq. (2)). -/
noncomputable def rastrigin2D (A x y : ℝ) : ℝ :=
  2 * A + x ^ 2 - A * Real.cos (2 * Real.pi * x) + y ^ 2 - A * Real.cos (2 * Real.pi * y)

/-- The `n`-dimensional Ackley benchmark function (`main.tex`, Eq. (3)). -/
noncomputable def ackley {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ))) -
    Real.exp ((∑ i : Fin n, Real.cos (2 * Real.pi * x i)) / (n : ℝ)) + 20 + Real.exp 1

/-- The 2-dimensional Ackley benchmark function (`main.tex`, Eq. (4)). -/
noncomputable def ackley2D (x y : ℝ) : ℝ :=
  -20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (x ^ 2 + y ^ 2))) -
    Real.exp ((1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) +
    20 + Real.exp 1

/-- Default offset bias `10^8` of the 2D-RA map (`main.tex`, Section 2.1.2). -/
def raBias : ℝ := (10 : ℝ) ^ 8

/-- Unwrapped first coordinate of the 2D-RA map prior to reduction modulo `1` (`main.tex`,
Eq. (5)). -/
noncomputable def raUnwrappedX (α β : ℕ) (bias x y : ℝ) : ℝ :=
  x ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * x) -
    ((α : ℝ) + bias) *
      Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2))

/-- Unwrapped second coordinate of the 2D-RA map prior to reduction modulo `1` (`main.tex`,
Eq. (5)). -/
noncomputable def raUnwrappedY (α β : ℕ) (bias x y : ℝ) : ℝ :=
  y ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * y) -
    ((α : ℝ) + bias) *
      Real.exp ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y)) + Real.exp 1

/-- The 2D-RA hyper-chaotic map `(x, y) ↦ (F₁(x, y) mod 1, F₂(x, y) mod 1)` (`main.tex`, Eq. (5)),
where `u mod 1` is the canonical fractional part `Int.fract u ∈ [0, 1)`. -/
noncomputable def raMap (α β : ℕ) (bias : ℝ) (pt : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract (raUnwrappedX α β bias pt.1 pt.2), Int.fract (raUnwrappedY α β bias pt.1 pt.2))

/-- The `n`-th iterate `(xₙ, yₙ)` of the 2D-RA map starting from `(x₀, y₀)`. -/
noncomputable def raOrbit (α β : ℕ) (bias x₀ y₀ : ℝ) (n : ℕ) : ℝ × ℝ :=
  (raMap α β bias)^[n] (x₀, y₀)

/-- The interleaved chaotic sequence `x₁, y₁, x₂, y₂, x₃, y₃, ...` generated by the 2D-RA map
(`main.tex`, Section 4.2). -/
noncomputable def raSequence (α β : ℕ) (bias x₀ y₀ : ℝ) (k : ℕ) : ℝ :=
  let pt := raOrbit α β bias x₀ y₀ (k / 2 + 1)
  if k % 2 = 0 then pt.1 else pt.2

/-- Explicit formula for `rastrigin`. -/
theorem rastrigin_eq {n : ℕ} (A : ℝ) (x : Fin n → ℝ) :
    rastrigin A x = A * (n : ℝ) + ∑ i : Fin n, ((x i) ^ 2 - A * Real.cos (2 * Real.pi * x i)) := by
  rfl

/-- Explicit formula for `rastrigin2D`. -/
theorem rastrigin2D_eq (A x y : ℝ) :
    rastrigin2D A x y =
      2 * A + x ^ 2 - A * Real.cos (2 * Real.pi * x) +
        y ^ 2 - A * Real.cos (2 * Real.pi * y) := by
  rfl

/-- Explicit formula for `ackley`. -/
theorem ackley_eq {n : ℕ} (x : Fin n → ℝ) :
    ackley x =
      -20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ))) -
        Real.exp ((∑ i : Fin n, Real.cos (2 * Real.pi * x i)) / (n : ℝ)) + 20 + Real.exp 1 := by
  rfl

/-- Explicit formula for `ackley2D`. -/
theorem ackley2D_eq (x y : ℝ) :
    ackley2D x y =
      -20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (x ^ 2 + y ^ 2))) -
        Real.exp ((1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) +
        20 + Real.exp 1 := by
  rfl

/-- Value of the default offset bias `raBias = 10^8`. -/
theorem raBias_eq : raBias = (10 : ℝ) ^ 8 := by
  rfl

/-- Explicit formula for `raUnwrappedX`. -/
theorem raUnwrappedX_eq (α β : ℕ) (bias x y : ℝ) :
    raUnwrappedX α β bias x y =
      x ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * x) -
        ((α : ℝ) + bias) *
          Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2)) := by
  rfl

/-- Explicit formula for `raUnwrappedY`. -/
theorem raUnwrappedY_eq (α β : ℕ) (bias x y : ℝ) :
    raUnwrappedY α β bias x y =
      y ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * y) -
        ((α : ℝ) + bias) *
          Real.exp ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) +
            (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y)) + Real.exp 1 := by
  rfl

/-- First coordinate of `raMap`. -/
@[simp]
theorem raMap_fst (α β : ℕ) (bias : ℝ) (pt : ℝ × ℝ) :
    (raMap α β bias pt).1 = Int.fract (raUnwrappedX α β bias pt.1 pt.2) := by
  rfl

/-- Second coordinate of `raMap`. -/
@[simp]
theorem raMap_snd (α β : ℕ) (bias : ℝ) (pt : ℝ × ℝ) :
    (raMap α β bias pt).2 = Int.fract (raUnwrappedY α β bias pt.1 pt.2) := by
  rfl

/-- Zeroth iterate of `raOrbit`. -/
@[simp]
theorem raOrbit_zero (α β : ℕ) (bias x₀ y₀ : ℝ) :
    raOrbit α β bias x₀ y₀ 0 = (x₀, y₀) := by
  rfl

/-- Step recurrence for `raOrbit`. -/
@[simp]
theorem raOrbit_succ (α β : ℕ) (bias x₀ y₀ : ℝ) (n : ℕ) :
    raOrbit α β bias x₀ y₀ (n + 1) = raMap α β bias (raOrbit α β bias x₀ y₀ n) := by
  exact Function.iterate_succ_apply' (raMap α β bias) n (x₀, y₀)

/-- Even indices of `raSequence` yield the `x`-coordinates `x₁, x₂, ...`. -/
theorem raSequence_even (α β : ℕ) (bias x₀ y₀ : ℝ) (k : ℕ) :
    raSequence α β bias x₀ y₀ (2 * k) = (raOrbit α β bias x₀ y₀ (k + 1)).1 := by
  simp [raSequence]

/-- Odd indices of `raSequence` yield the `y`-coordinates `y₁, y₂, ...`. -/
theorem raSequence_odd (α β : ℕ) (bias x₀ y₀ : ℝ) (k : ℕ) :
    raSequence α β bias x₀ y₀ (2 * k + 1) = (raOrbit α β bias x₀ y₀ (k + 1)).2 := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [raSequence, hdiv]

/-! ### 3. Self-Adaptive Diffusion (Section 3) -/

/-- Row-major predecessor index of linear pixel position `k > 0` in an image with `N` columns
(`main.tex`, Section 3.1.1): `(i, j - 1)` when `j > 0`, and `(i - 1, 0)` when `j = 0`. -/
def predNat (N k : ℕ) : ℕ :=
  if k % N = 0 then k - N else k - 1

/-- Explicit formula for `predNat`. -/
theorem predNat_eq (N k : ℕ) : predNat N k = if k % N = 0 then k - N else k - 1 := by
  rfl

/-- The row-major predecessor index is strictly smaller than `k` whenever `0 < N` and `0 < k`. -/
theorem predNat_lt {N k : ℕ} (hN : 0 < N) (hk : 0 < k) : predNat N k < k := by
  rw [predNat_eq]
  split_ifs with h
  · have hdvd : N ∣ k := Nat.dvd_of_mod_eq_zero h
    have hle : N ≤ k := Nat.le_of_dvd hk hdvd
    omega
  · omega

/-- Predecessor index in `Fin (M * N)` for any non-origin pixel `k` (`0 < k.val`). -/
def predIdx {M N : ℕ} (k : Fin (M * N)) (hk : 0 < k.val) : Fin (M * N) :=
  have hN : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    have := k.isLt
    simp [hN0] at this
  ⟨predNat N k.val, lt_trans (predNat_lt hN hk) k.isLt⟩

/-- Value of `predIdx` equals `predNat`. -/
theorem predIdx_val {M N : ℕ} (k : Fin (M * N)) (hk : 0 < k.val) :
    (predIdx k hk).val = predNat N k.val := by
  rfl

/-- Every non-origin pixel has a strictly earlier row-major predecessor. -/
theorem predIdx_val_lt {M N : ℕ} (k : Fin (M * N)) (hk : 0 < k.val) :
    (predIdx k hk).val < k.val := by
  have hN : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    have := k.isLt
    simp [hN0] at this
  exact predNat_lt hN hk

/-- Unsigned distance `|a - b|` between two natural numbers. -/
def natDist (a b : ℕ) : ℕ :=
  Int.natAbs ((a : ℤ) - (b : ℤ))

/-- Explicit formula for `natDist`. -/
theorem natDist_eq (a b : ℕ) : natDist a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  rfl

/-- Radial distance key from predicted grayscale `p` to grayscale slot `x`, breaking equal-distance
ties according to `leftFirst` (`true` places `p - d` before `p + d`; `false` places `p + d` before
`p - d`). Once one side is exhausted, no cross-placement occurs (`main.tex`, Section 3.1.2). -/
def radialKey {L : ℕ} (leftFirst : Bool) (p x : Fin L) : ℕ ×ₗ Bool :=
  toLex (natDist x.val p.val,
    if leftFirst then decide (p.val < x.val) else decide (x.val < p.val))

/-- Explicit formula for `radialKey`. -/
theorem radialKey_eq {L : ℕ} (leftFirst : Bool) (p x : Fin L) :
    radialKey leftFirst p x =
      toLex (natDist x.val p.val,
        if leftFirst then decide (p.val < x.val) else decide (x.val < p.val)) := by
  rfl

/-- Radial slot ordering around predicted value `p`: `radialOrder leftFirst p r` is the `r`-th
closest grayscale slot to `p`. -/
def radialOrder {L : ℕ} (leftFirst : Bool) (p : Fin L) : Equiv.Perm (Fin L) :=
  Tuple.sort (radialKey leftFirst p)

/-- Stable ascending frequency ordering of grayscale levels: `freqOrder w r` is the `r`-th
least-weighted grayscale level, breaking ties by smaller grayscale index (`main.tex`, Section
3.1.2). -/
noncomputable def freqOrder {L : ℕ} (w : Fin L → ℝ) : Equiv.Perm (Fin L) :=
  Tuple.sort w

/-- Single-step self-adaptive diffusion bijection (`main.tex`, Section 3.1.2): maps grayscale `x`
at radial rank `r` from prediction `p` to the `r`-th least-frequent grayscale level under `w`. -/
noncomputable def diffusionStepPerm {L : ℕ} (leftFirst : Bool) (w : Fin L → ℝ) (p : Fin L) :
    Equiv.Perm (Fin L) :=
  (radialOrder leftFirst p).symm.trans (freqOrder w)

/-- Explicit formula for `radialOrder`. -/
theorem radialOrder_eq {L : ℕ} (leftFirst : Bool) (p : Fin L) :
    radialOrder leftFirst p = Tuple.sort (radialKey leftFirst p) := by
  rfl

/-- Explicit formula for `freqOrder`. -/
theorem freqOrder_eq {L : ℕ} (w : Fin L → ℝ) :
    freqOrder w = Tuple.sort w := by
  rfl

/-- Forward evaluation of `diffusionStepPerm`. -/
theorem diffusionStepPerm_apply {L : ℕ} (leftFirst : Bool) (w : Fin L → ℝ) (p x : Fin L) :
    diffusionStepPerm leftFirst w p x = freqOrder w ((radialOrder leftFirst p).symm x) := by
  rfl

/-- Inverse evaluation of `diffusionStepPerm`. -/
theorem diffusionStepPerm_symm_apply {L : ℕ} (leftFirst : Bool) (w : Fin L → ℝ) (p y : Fin L) :
    (diffusionStepPerm leftFirst w p).symm y = radialOrder leftFirst p ((freqOrder w).symm y) := by
  rfl

/-- Combined grayscale weight `count(g) + init(g)` incorporating chaotic sequence initialization
(`main.tex`, Section 3.2). -/
def histogramWeight {L : ℕ} (count : Fin L → ℕ) (init : Fin L → ℝ) (g : Fin L) : ℝ :=
  (count g : ℝ) + init g

/-- Pointwise evaluation of `histogramWeight`. -/
theorem histogramWeight_apply {L : ℕ} (count : Fin L → ℕ) (init : Fin L → ℝ) (g : Fin L) :
    histogramWeight count init g = (count g : ℝ) + init g := by
  rfl

/-- Prefix state `(hist, out)` of row-major self-adaptive diffusion after processing the first `t`
pixels (`t ≤ M * N`). -/
noncomputable def diffusePrefix {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (plain : Fin (M * N) → Fin L) :
    (t : ℕ) → t ≤ M * N → (Fin L → ℕ) × (Fin (M * N) → Fin L)
  | 0, _ => (fun _ ↦ 0, plain)
  | t + 1, ht =>
    let st := diffusePrefix leftFirst init plain t (Nat.le_of_succ_le ht)
    let k : Fin (M * N) := ⟨t, ht⟩
    let y : Fin L :=
      if h0 : t = 0 then plain k
      else
        let p := plain (predIdx k (Nat.pos_of_ne_zero h0))
        diffusionStepPerm leftFirst (histogramWeight st.1 init) p (plain k)
    (Function.update st.1 y (st.1 y + 1), Function.update st.2 k y)

/-- Prefix state `(hist, recPlain)` of row-major inverse self-adaptive diffusion after recovering
the first `t` pixels (`t ≤ M * N`). -/
noncomputable def undiffusePrefix {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Fin (M * N) → Fin L) :
    (t : ℕ) → t ≤ M * N → (Fin L → ℕ) × (Fin (M * N) → Fin L)
  | 0, _ => (fun _ ↦ 0, cipher)
  | t + 1, ht =>
    let st := undiffusePrefix leftFirst init cipher t (Nat.le_of_succ_le ht)
    let k : Fin (M * N) := ⟨t, ht⟩
    let x : Fin L :=
      if h0 : t = 0 then cipher k
      else
        let p := st.2 (predIdx k (Nat.pos_of_ne_zero h0))
        (diffusionStepPerm leftFirst (histogramWeight st.1 init) p).symm (cipher k)
    (Function.update st.1 (cipher k) (st.1 (cipher k) + 1), Function.update st.2 k x)

/-- Base case `t = 0` of `diffusePrefix`. -/
@[simp]
theorem diffusePrefix_zero {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (plain : Fin (M * N) → Fin L) :
    diffusePrefix leftFirst init plain 0 (Nat.zero_le _) = (fun _ ↦ 0, plain) := by
  rfl

/-- First-pixel step `t = 1` of `diffusePrefix`: pixel `0` stays unchanged and increments its
histogram count to `1`. -/
theorem diffusePrefix_succ_zero {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (plain : Fin (M * N) → Fin L) (h1 : 1 ≤ M * N) :
    diffusePrefix leftFirst init plain 1 h1 =
      (Function.update (fun _ ↦ 0) (plain ⟨0, h1⟩) 1,
        Function.update plain ⟨0, h1⟩ (plain ⟨0, h1⟩)) := by
  simp [diffusePrefix]

/-- Inductive step `t + 1` (`0 < t`) of `diffusePrefix`. -/
theorem diffusePrefix_succ_pos {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (plain : Fin (M * N) → Fin L) {t : ℕ} (ht0 : 0 < t) (ht : t + 1 ≤ M * N) :
    let st := diffusePrefix leftFirst init plain t (Nat.le_of_succ_le ht)
    let k : Fin (M * N) := ⟨t, ht⟩
    let y := diffusionStepPerm leftFirst (histogramWeight st.1 init)
      (plain (predIdx k ht0)) (plain k)
    diffusePrefix leftFirst init plain (t + 1) ht =
      (Function.update st.1 y (st.1 y + 1), Function.update st.2 k y) := by
  have hne : t ≠ 0 := Nat.ne_of_gt ht0
  simp [diffusePrefix, hne]

/-- Base case `t = 0` of `undiffusePrefix`. -/
@[simp]
theorem undiffusePrefix_zero {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Fin (M * N) → Fin L) :
    undiffusePrefix leftFirst init cipher 0 (Nat.zero_le _) = (fun _ ↦ 0, cipher) := by
  rfl

/-- First-pixel step `t = 1` of `undiffusePrefix`. -/
theorem undiffusePrefix_succ_zero {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Fin (M * N) → Fin L) (h1 : 1 ≤ M * N) :
    undiffusePrefix leftFirst init cipher 1 h1 =
      (Function.update (fun _ ↦ 0) (cipher ⟨0, h1⟩) 1,
        Function.update cipher ⟨0, h1⟩ (cipher ⟨0, h1⟩)) := by
  simp [undiffusePrefix]

/-- Inductive step `t + 1` (`0 < t`) of `undiffusePrefix`. -/
theorem undiffusePrefix_succ_pos {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Fin (M * N) → Fin L) {t : ℕ} (ht0 : 0 < t) (ht : t + 1 ≤ M * N) :
    let st := undiffusePrefix leftFirst init cipher t (Nat.le_of_succ_le ht)
    let k : Fin (M * N) := ⟨t, ht⟩
    let x := (diffusionStepPerm leftFirst (histogramWeight st.1 init)
      (st.2 (predIdx k ht0))).symm (cipher k)
    undiffusePrefix leftFirst init cipher (t + 1) ht =
      (Function.update st.1 (cipher k) (st.1 (cipher k) + 1), Function.update st.2 k x) := by
  have hne : t ≠ 0 := Nat.ne_of_gt ht0
  simp [undiffusePrefix, hne]

/-- Self-adaptive diffusion of an `M × N` image (`main.tex`, Section 3). -/
noncomputable def adaptiveDiffuse {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (img : Image M N L) : Image M N L :=
  linearToImage (diffusePrefix leftFirst init (imageToLinear img) (M * N) le_rfl).2

/-- Inverse self-adaptive diffusion of an `M × N` image (`main.tex`, Section 4.5). -/
noncomputable def adaptiveUndiffuse {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Image M N L) : Image M N L :=
  linearToImage (undiffusePrefix leftFirst init (imageToLinear cipher) (M * N) le_rfl).2

/-- Characterization of `adaptiveDiffuse` in terms of `diffusePrefix`. -/
theorem adaptiveDiffuse_eq {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (img : Image M N L) :
    adaptiveDiffuse leftFirst init img =
      linearToImage (diffusePrefix leftFirst init (imageToLinear img) (M * N) le_rfl).2 := by
  rfl

/-- Characterization of `adaptiveUndiffuse` in terms of `undiffusePrefix`. -/
theorem adaptiveUndiffuse_eq {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Image M N L) :
    adaptiveUndiffuse leftFirst init cipher =
      linearToImage (undiffusePrefix leftFirst init (imageToLinear cipher) (M * N) le_rfl).2 := by
  rfl

/-! ### 4. SHA-256 Key Generation and Chaotic Sequence Derivation (Section 4.2) -/

/-- Serialize an 8-bit grayscale image into a 1D byte stream in row-major order (`main.tex`,
Section 4.2). -/
def imageToBytes {M N : ℕ} (img : GrayImage M N) : List Byte :=
  List.ofFn (imageToLinear img)

/-- Length of the serialized byte stream of an `M × N` grayscale image. -/
@[simp]
theorem length_imageToBytes {M N : ℕ} (img : GrayImage M N) :
    (imageToBytes img).length = M * N := by
  simp [imageToBytes]

/-- Pack four unsigned bytes in big-endian order into a 32-bit word (`Word32 = BitVec 32`). -/
def word32OfBytesBE (b0 b1 b2 b3 : Byte) : Word32 :=
  BitVec.ofNat 32 (((b0.val * 256 + b1.val) * 256 + b2.val) * 256 + b3.val)

/-- Unsigned integer value of `word32OfBytesBE` equals the big-endian base-256 expansion. -/
theorem word32OfBytesBE_toNat (b0 b1 b2 b3 : Byte) :
    (word32OfBytesBE b0 b1 b2 b3).toNat =
      ((b0.val * 256 + b1.val) * 256 + b2.val) * 256 + b3.val := by
  have hb0 : b0.val < 256 := b0.isLt
  have hb1 : b1.val < 256 := b1.isLt
  have hb2 : b2.val < 256 := b2.isLt
  have hb3 : b3.val < 256 := b3.isLt
  have hlt : ((b0.val * 256 + b1.val) * 256 + b2.val) * 256 + b3.val < 2 ^ 32 := by omega
  rw [word32OfBytesBE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Partition a 256-bit key (`FixedBytes 32`) evenly into 8 segments of 32 bits each
(`α₁, α₂, β₁, β₂, x_init1, x_init2, y_init1, y_init2`; `main.tex`, Section 4.2). -/
def splitHashWords (k : FixedBytes 32) : Fin 8 → Word32 :=
  fun s ↦
    word32OfBytesBE
      (k ⟨4 * s.val, by omega⟩)
      (k ⟨4 * s.val + 1, by omega⟩)
      (k ⟨4 * s.val + 2, by omega⟩)
      (k ⟨4 * s.val + 3, by omega⟩)

/-- Segment-wise formula for `splitHashWords`. -/
theorem splitHashWords_apply (k : FixedBytes 32) (s : Fin 8) :
    splitHashWords k s =
      word32OfBytesBE
        (k ⟨4 * s.val, by omega⟩)
        (k ⟨4 * s.val + 1, by omega⟩)
        (k ⟨4 * s.val + 2, by omega⟩)
        (k ⟨4 * s.val + 3, by omega⟩) := by
  rfl

/-- The four chaotic-map parameters `(α, β, x_init, y_init)` derived from a 256-bit key
(`main.tex`, Section 4.2). -/
@[ext]
structure KeyParams where
  /-- Integer parameter `α = (α₁ xor α₂).toNat`. -/
  alpha : ℕ
  /-- Integer parameter `β = (β₁ xor β₂).toNat`. -/
  beta : ℕ
  /-- Initial coordinate `x_init = 1 / ((x_init1 xor x_init2).toNat + 1)`. -/
  xInit : ℝ
  /-- Initial coordinate `y_init = 1 / ((y_init1 xor y_init2).toNat + 1)`. -/
  yInit : ℝ

/-- Derive `(α, β, x_init, y_init)` from a 256-bit key `k : FixedBytes 32` via XOR on its eight
32-bit segments (`main.tex`, Section 4.2). -/
noncomputable def deriveKeyParams (k : FixedBytes 32) : KeyParams :=
  let w := splitHashWords k
  { alpha := (w 0 ^^^ w 1).toNat
    beta := (w 2 ^^^ w 3).toNat
    xInit := 1 / (((w 4 ^^^ w 5).toNat : ℝ) + 1)
    yInit := 1 / (((w 6 ^^^ w 7).toNat : ℝ) + 1) }

/-- Formula for `(deriveKeyParams k).alpha`. -/
@[simp]
theorem deriveKeyParams_alpha (k : FixedBytes 32) :
    (deriveKeyParams k).alpha = (splitHashWords k 0 ^^^ splitHashWords k 1).toNat := by
  rfl

/-- Formula for `(deriveKeyParams k).beta`. -/
@[simp]
theorem deriveKeyParams_beta (k : FixedBytes 32) :
    (deriveKeyParams k).beta = (splitHashWords k 2 ^^^ splitHashWords k 3).toNat := by
  rfl

/-- Formula for `(deriveKeyParams k).xInit`. -/
@[simp]
theorem deriveKeyParams_xInit (k : FixedBytes 32) :
    (deriveKeyParams k).xInit =
      1 / (((splitHashWords k 4 ^^^ splitHashWords k 5).toNat : ℝ) + 1) := by
  rfl

/-- Formula for `(deriveKeyParams k).yInit`. -/
@[simp]
theorem deriveKeyParams_yInit (k : FixedBytes 32) :
    (deriveKeyParams k).yInit =
      1 / (((splitHashWords k 6 ^^^ splitHashWords k 7).toNat : ℝ) + 1) := by
  rfl

/-- Derive the 256-bit encryption key of an 8-bit grayscale image via FIPS 180-4 SHA-256
(`Cslib.Crypto.SHA2.sha256`; `main.tex`, Section 4.2). -/
def deriveImageKey {M N : ℕ} (img : GrayImage M N) : FixedBytes 32 :=
  sha256 (imageToBytes img)

/-- Formula for `deriveImageKey`. -/
theorem deriveImageKey_eq {M N : ℕ} (img : GrayImage M N) :
    deriveImageKey img = sha256 (imageToBytes img) := by
  rfl

/-- The chaotic sequence generated by the 2D-RA map from a 256-bit key `k` (`main.tex`,
Section 4.2). -/
noncomputable def keyChaoticSeq (k : FixedBytes 32) : ℕ → ℝ :=
  let p := deriveKeyParams k
  raSequence p.alpha p.beta raBias p.xInit p.yInit

/-- Pointwise evaluation of `keyChaoticSeq`. -/
theorem keyChaoticSeq_apply (k : FixedBytes 32) (n : ℕ) :
    keyChaoticSeq k n =
      raSequence (deriveKeyParams k).alpha (deriveKeyParams k).beta raBias
        (deriveKeyParams k).xInit (deriveKeyParams k).yInit n := by
  rfl

/-- Initial histogram weights drawn from the first `L` entries of the key's chaotic sequence
(`main.tex`, Section 3.2). -/
noncomputable def diffusionInitSeq (L : ℕ) (k : FixedBytes 32) : Fin L → ℝ :=
  fun g ↦ keyChaoticSeq k g.val

/-- Pointwise evaluation of `diffusionInitSeq`. -/
theorem diffusionInitSeq_apply (L : ℕ) (k : FixedBytes 32) (g : Fin L) :
    diffusionInitSeq L k g = keyChaoticSeq k g.val := by
  rfl

/-- Matrix-length chaotic sequence drawn from the first `M * N` entries of the key's chaotic
sequence for the confusion stage (`main.tex`, Section 4.4). -/
noncomputable def confusionSeq (M N : ℕ) (k : FixedBytes 32) : Fin (M * N) → ℝ :=
  fun idx ↦ keyChaoticSeq k idx.val

/-- Pointwise evaluation of `confusionSeq`. -/
theorem confusionSeq_apply (M N : ℕ) (k : FixedBytes 32) (idx : Fin (M * N)) :
    confusionSeq M N k idx = keyChaoticSeq k idx.val := by
  rfl

/-! ### 5. Confusion, Full Encryption, Decryption, and RGB Extension (Sections 4.4–4.5 & 7) -/

/-- Stable ranking matrix of a chaotic sequence `seq : Fin n → ℝ`: assigns each linear position
its unique rank in ascending order, breaking ties by earlier position (`main.tex`, Section 4.4). -/
noncomputable def rankingPerm {n : ℕ} (seq : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (Tuple.sort seq).symm

/-- Induced 2D coordinate permutation on `Fin M × Fin N` corresponding to `rankingPerm seq`. -/
noncomputable def confusionPerm {M N : ℕ} (seq : Fin (M * N) → ℝ) :
    Equiv.Perm (Fin M × Fin N) :=
  (finProdFinEquiv.trans (rankingPerm seq)).trans finProdFinEquiv.symm

/-- Formula for `rankingPerm`. -/
theorem rankingPerm_eq {n : ℕ} (seq : Fin n → ℝ) :
    rankingPerm seq = (Tuple.sort seq).symm := by
  rfl

/-- Formula for `confusionPerm`. -/
theorem confusionPerm_eq {M N : ℕ} (seq : Fin (M * N) → ℝ) :
    confusionPerm seq = (finProdFinEquiv.trans (rankingPerm seq)).trans finProdFinEquiv.symm := by
  rfl

/-- Confuse (scramble) an `M × N` image by rearranging pixel positions via `confusionPerm seq`
(`main.tex`, Section 4.4). -/
noncomputable def confuse {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img : Image M N L) :
    Image M N L :=
  fun i j ↦ let p := confusionPerm seq (i, j); img p.1 p.2

/-- Invert the confusion permutation on an `M × N` image (`main.tex`, Section 4.5). -/
noncomputable def unconfuse {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img : Image M N L) :
    Image M N L :=
  fun i j ↦ let p := (confusionPerm seq).symm (i, j); img p.1 p.2

/-- Pointwise evaluation of `confuse`. -/
theorem confuse_apply {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img : Image M N L)
    (i : Fin M) (j : Fin N) :
    confuse seq img i j = img (confusionPerm seq (i, j)).1 (confusionPerm seq (i, j)).2 := by
  rfl

/-- Pointwise evaluation of `unconfuse`. -/
theorem unconfuse_apply {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img : Image M N L)
    (i : Fin M) (j : Fin N) :
    unconfuse seq img i j =
      img ((confusionPerm seq).symm (i, j)).1 ((confusionPerm seq).symm (i, j)).2 := by
  rfl

/-- Encrypt an `M × N` image under a 256-bit key `k`: chaotic-initialized self-adaptive diffusion
followed by chaotic-ranking confusion (`main.tex`, Sections 4.1–4.4). -/
noncomputable def encryptWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (img : Image M N L) : Image M N L :=
  confuse (confusionSeq M N k) (adaptiveDiffuse leftFirst (diffusionInitSeq L k) img)

/-- Decrypt an `M × N` image under a known 256-bit key `k`: inverse confusion followed by inverse
self-adaptive diffusion (`main.tex`, Section 4.5). -/
noncomputable def decryptWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (cipher : Image M N L) : Image M N L :=
  adaptiveUndiffuse leftFirst (diffusionInitSeq L k) (unconfuse (confusionSeq M N k) cipher)

/-- Expansion of `encryptWithKey` into confusion of diffused image. -/
theorem encryptWithKey_eq {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (img : Image M N L) :
    encryptWithKey leftFirst k img =
      confuse (confusionSeq M N k) (adaptiveDiffuse leftFirst (diffusionInitSeq L k) img) := by
  rfl

/-- Expansion of `decryptWithKey` into inverse diffusion of unconfused image. -/
theorem decryptWithKey_eq {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (cipher : Image M N L) :
    decryptWithKey leftFirst k cipher =
      adaptiveUndiffuse leftFirst (diffusionInitSeq L k)
        (unconfuse (confusionSeq M N k) cipher) := by
  rfl

/-- Full self-keyed image encryption (`main.tex`, Sections 4.1–4.4): derives the 256-bit key via
SHA-256 of the plaintext image and returns `(key, ciphertext)`. -/
noncomputable def encryptImage {M N : ℕ} (leftFirst : Bool) (img : GrayImage M N) :
    FixedBytes 32 × GrayImage M N :=
  let k := deriveImageKey img
  (k, encryptWithKey leftFirst k img)

/-- Key projection of `encryptImage`. -/
@[simp]
theorem encryptImage_fst {M N : ℕ} (leftFirst : Bool) (img : GrayImage M N) :
    (encryptImage leftFirst img).1 = deriveImageKey img := by
  rfl

/-- Ciphertext projection of `encryptImage`. -/
@[simp]
theorem encryptImage_snd {M N : ℕ} (leftFirst : Bool) (img : GrayImage M N) :
    (encryptImage leftFirst img).2 = encryptWithKey leftFirst (deriveImageKey img) img := by
  rfl

/-- Channel-wise RGB color image encryption (`main.tex`, Section 7). -/
noncomputable def encryptRGBWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (img : RGBImage M N L) : RGBImage M N L :=
  fun c ↦ encryptWithKey leftFirst k (img c)

/-- Channel-wise RGB color image decryption (`main.tex`, Section 7). -/
noncomputable def decryptRGBWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (cipher : RGBImage M N L) : RGBImage M N L :=
  fun c ↦ decryptWithKey leftFirst k (cipher c)

/-- Channel-wise evaluation of `encryptRGBWithKey`. -/
theorem encryptRGBWithKey_apply {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (img : RGBImage M N L) (c : Fin 3) :
    encryptRGBWithKey leftFirst k img c = encryptWithKey leftFirst k (img c) := by
  rfl

/-- Channel-wise evaluation of `decryptRGBWithKey`. -/
theorem decryptRGBWithKey_apply {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (cipher : RGBImage M N L) (c : Fin 3) :
    decryptRGBWithKey leftFirst k cipher c = decryptWithKey leftFirst k (cipher c) := by
  rfl

end Papers.arxiv_2509_06754

end
