module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Madani, El-Bay Bourennane, "Visually
   Image Encryption and Compression Using a CNN-Based Auto Encoder", arXiv:2504.00497,
   https://arxiv.org/abs/2504.00497, DOI: https://doi.org/10.5121/ijcnc.2025.17207. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Data.Finset.Max
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Dense
import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for CNN Autoencoder Visual Image Encryption and Compression

This module defines the mathematical carriers, cryptographic masking schemes, CNN autoencoder
building blocks, reconstruction loss, and transmission-time model for `arXiv:2504.00497`,
*Visually Image Encryption and Compression Using a CNN-Based Auto Encoder* (Mahdi Madani and
El-Bay Bourennane).

## Main definitions

- `Papers.arxiv_2504_00497.ImageShape`, `cifar10Shape`, `cifar10LatentShape`, `mnist3ChShape`,
  `mnistLatentShape`: image dimensions and byte/bit widths (§1, §4.1, §4.2).
- `Papers.arxiv_2504_00497.DatasetSplit`, `cifar10Dataset`, `mnistDataset`: dataset class and
  train/test partitions (§4.1).
- `Papers.arxiv_2504_00497.ImageBits`, `PixelTensor`, `maskPixelTensor`, `imageMaskScheme`,
  `pixelMaskScheme`: symmetric bitwise-XOR visual masking on canonical `Cslib` encryption schemes
  (`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `otp`; §1, §3, §4.2).
- `Papers.arxiv_2504_00497.ImageTensor`, `Conv2DKernel`, `conv2D`, `reluLayer`, `denseLayer`,
  `maxPool2D`, `upsample2D`: CNN autoencoder layers built on `TauCeti.Neuromanifold` and Mathlib
  (§3, Fig. 2).
- `Papers.arxiv_2504_00497.Autoencoder`, `MaskedAutoencoder`, `imageMSE`,
  `autoencoderEmpiricalMSE`: autoencoder encoder–decoder pairs and MSE empirical risk wired to
  `Cslib.MachineLearning.empiricalRisk` (§3).
- `Papers.arxiv_2504_00497.transmissionTimeMicros`: data-transfer time model in microseconds
  (§4.2).
-/

public section

namespace Papers.arxiv_2504_00497

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-! ### Image Shapes and Dataset Partitions -/

/-- Spatial, channel, and bit-depth dimensions of a digital image tensor (§1, §4.1, §4.2). -/
@[ext]
structure ImageShape where
  /-- Image height in pixels. -/
  height : ℕ
  /-- Image width in pixels. -/
  width : ℕ
  /-- Number of channels (e.g. 3 for RGB color, 1 for grayscale, 16 for latent feature maps). -/
  channels : ℕ
  /-- Bit depth per channel entry (e.g. 8 bits per channel). -/
  bitsPerChannel : ℕ
  deriving DecidableEq, Repr

/-- Number of scalar channel entries (`height * width * channels`), equal to byte size for
8-bit channels (§1, §4.2). -/
@[expose] def ImageShape.entryCount (shape : ImageShape) : ℕ :=
  shape.height * shape.width * shape.channels

/-- Total bit width `height * width * channels * bitsPerChannel` of an image tensor (§4.2). -/
@[expose] def ImageShape.bitWidth (shape : ImageShape) : ℕ :=
  shape.entryCount * shape.bitsPerChannel

/-- CIFAR-10 color image shape: `32 × 32 × 3` entries at 8 bits each (3,072 bytes = 24,576 bits;
§1, §4.1, §4.2). -/
@[expose] def cifar10Shape : ImageShape :=
  { height := 32, width := 32, channels := 3, bitsPerChannel := 8 }

/-- CIFAR-10 encoded latent tensor shape: `8 × 8 × 16` entries at 8 bits each
(1,024 bytes = 8,192 bits; §1, §4.2). -/
@[expose] def cifar10LatentShape : ImageShape :=
  { height := 8, width := 8, channels := 16, bitsPerChannel := 8 }

/-- MNIST 3-channel input shape matching §1 (`28 × 28 × 3` bytes = 2,352 bytes at
8 bits/channel). -/
@[expose] def mnist3ChShape : ImageShape :=
  { height := 28, width := 28, channels := 3, bitsPerChannel := 8 }

/-- MNIST encoded latent / single-channel `28 × 28` shape (`784` bytes at 8 bits/channel; §1,
§4.1). -/
@[expose] def mnistLatentShape : ImageShape :=
  { height := 28, width := 28, channels := 1, bitsPerChannel := 8 }

/-- Balanced multi-class dataset split into training and test images per class (§4.1). -/
@[ext]
structure DatasetSplit where
  /-- Number of classes. -/
  numClasses : ℕ
  /-- Training images per class. -/
  trainPerClass : ℕ
  /-- Test images per class. -/
  testPerClass : ℕ
  deriving DecidableEq, Repr

/-- Total number of images in each class. -/
@[expose] def DatasetSplit.perClassCount (d : DatasetSplit) : ℕ :=
  d.trainPerClass + d.testPerClass

/-- Total number of training images across all classes. -/
@[expose] def DatasetSplit.trainCount (d : DatasetSplit) : ℕ :=
  d.numClasses * d.trainPerClass

/-- Total number of test images across all classes. -/
@[expose] def DatasetSplit.testCount (d : DatasetSplit) : ℕ :=
  d.numClasses * d.testPerClass

/-- Total number of images across all classes. -/
@[expose] def DatasetSplit.totalCount (d : DatasetSplit) : ℕ :=
  d.numClasses * d.perClassCount

/-- Total dataset size equals the sum of training and test set sizes. -/
theorem DatasetSplit.totalCount_eq_add (d : DatasetSplit) :
    d.totalCount = d.trainCount + d.testCount := by
  simp only [DatasetSplit.totalCount, DatasetSplit.perClassCount, DatasetSplit.trainCount,
    DatasetSplit.testCount, Nat.mul_add]

/-- CIFAR-10 dataset split: 10 classes, 5,000 train and 1,000 test images per class (§4.1). -/
@[expose] def cifar10Dataset : DatasetSplit :=
  { numClasses := 10, trainPerClass := 5000, testPerClass := 1000 }

/-- MNIST dataset split: 10 classes, 5,000 train and 1,000 test images per class (§4.1). -/
@[expose] def mnistDataset : DatasetSplit :=
  { numClasses := 10, trainPerClass := 5000, testPerClass := 1000 }

/-! ### Bit-Level Image Carriers and Symmetric XOR Masking -/

/-- Flattened bit-vector representation of an image with shape `shape`. -/
abbrev ImageBits (shape : ImageShape) : Type :=
  BitVec shape.bitWidth

/-- Pixel- and channel-indexed bit-vector image tensor with shape `shape`. -/
abbrev PixelTensor (shape : ImageShape) : Type :=
  Fin shape.height → Fin shape.width → Fin shape.channels → BitVec shape.bitsPerChannel

/-- Canonical equivalence between `BitVec n` and `Fin (2 ^ n)`. -/
private def bitVecEquivFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := BitVec.ofFin_toFin
  right_inv := BitVec.toFin_ofFin

/-- Cardinality of `BitVec n` is `2 ^ n`. -/
private theorem card_bitVec_eq (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (bitVecEquivFin n), Fintype.card_fin]

/-- Cardinality of the flattened bit-level image space is `2 ^ shape.bitWidth`. -/
theorem card_imageBits (shape : ImageShape) :
    Fintype.card (ImageBits shape) = 2 ^ shape.bitWidth :=
  card_bitVec_eq shape.bitWidth

/-- Cardinality of the pixel-indexed image and mask space is `2 ^ shape.bitWidth` (§4.2). -/
theorem card_pixelTensor (shape : ImageShape) :
    Fintype.card (PixelTensor shape) = 2 ^ shape.bitWidth := by
  simp only [PixelTensor, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_bitVec_eq, ImageShape.bitWidth, ImageShape.entryCount]
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  ac_rfl

/-- Pixel-wise bitwise XOR combination of a secret key mask and a plain image (§1, §3, §5). -/
def maskPixelTensor {shape : ImageShape} (mask plain : PixelTensor shape) : PixelTensor shape :=
  fun r c ch ↦ mask r c ch ^^^ plain r c ch

/-- Coordinate evaluation of `maskPixelTensor`. -/
theorem maskPixelTensor_apply {shape : ImageShape} (mask plain : PixelTensor shape)
    (r : Fin shape.height) (c : Fin shape.width) (ch : Fin shape.channels) :
    maskPixelTensor mask plain r c ch = mask r c ch ^^^ plain r c ch := by rfl

/-- Applying the same pixel mask twice recovers the original plain image (§1, §3). -/
@[simp] theorem maskPixelTensor_involutive {shape : ImageShape} (mask plain : PixelTensor shape) :
    maskPixelTensor mask (maskPixelTensor mask plain) = plain := by
  funext r c ch
  simp only [maskPixelTensor_apply, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Commutativity of pixel-wise XOR masking. -/
theorem maskPixelTensor_comm {shape : ImageShape} (x y : PixelTensor shape) :
    maskPixelTensor x y = maskPixelTensor y x := by
  funext r c ch
  exact BitVec.xor_comm (x r c ch) (y r c ch)

/-- Associativity of pixel-wise XOR masking. -/
theorem maskPixelTensor_assoc {shape : ImageShape} (x y z : PixelTensor shape) :
    maskPixelTensor (maskPixelTensor x y) z = maskPixelTensor x (maskPixelTensor y z) := by
  funext r c ch
  exact BitVec.xor_assoc (x r c ch) (y r c ch) (z r c ch)

/-- Masking with a fixed key is a self-inverse permutation of `PixelTensor shape`. -/
def maskPixelTensorEquiv {shape : ImageShape} (mask : PixelTensor shape) :
    Equiv.Perm (PixelTensor shape) where
  toFun := maskPixelTensor mask
  invFun := maskPixelTensor mask
  left_inv := maskPixelTensor_involutive mask
  right_inv := maskPixelTensor_involutive mask

/-- Forward evaluation of `maskPixelTensorEquiv`. -/
theorem maskPixelTensorEquiv_apply {shape : ImageShape}
    (mask plain : PixelTensor shape) :
    maskPixelTensorEquiv mask plain = maskPixelTensor mask plain := by rfl

/-- Inverse evaluation of `maskPixelTensorEquiv`. -/
theorem maskPixelTensorEquiv_symm_apply {shape : ImageShape}
    (mask cipher : PixelTensor shape) :
    (maskPixelTensorEquiv mask).symm cipher = maskPixelTensor mask cipher := by rfl

/-- Flattened bit-level visual masking instantiated directly as `Cslib`'s one-time pad
`Cslib.Crypto.Protocols.PerfectSecrecy.otp` on `shape.bitWidth` bits (§1, §3, §4.2). -/
noncomputable def imageMaskScheme (shape : ImageShape) :
    EncScheme (ImageBits shape) (ImageBits shape) (ImageBits shape) :=
  otp shape.bitWidth

/-- `imageMaskScheme` agrees definitionally with `Cslib.Crypto.Protocols.PerfectSecrecy.otp`. -/
theorem imageMaskScheme_eq_otp (shape : ImageShape) :
    imageMaskScheme shape = otp shape.bitWidth := by rfl

/-- Pixel-indexed visual XOR masking packaged as a `Cslib` symmetric encryption scheme with a
uniform random secret mask (§1, §3, §4.2). -/
noncomputable def pixelMaskScheme (shape : ImageShape) :
    EncScheme (PixelTensor shape) (PixelTensor shape) (PixelTensor shape) :=
  EncScheme.ofPure (uniformOfFintype (PixelTensor shape)) maskPixelTensor maskPixelTensor
    fun mask plain ↦ maskPixelTensor_involutive mask plain

/-- The key-generation distribution of `pixelMaskScheme` is uniform on `PixelTensor shape`. -/
@[simp] theorem pixelMaskScheme_gen (shape : ImageShape) :
    (pixelMaskScheme shape).gen = uniformOfFintype (PixelTensor shape) := by rfl

/-- Encryption in `pixelMaskScheme` applies `maskPixelTensor` deterministically. -/
@[simp] theorem pixelMaskScheme_enc (shape : ImageShape) (mask plain : PixelTensor shape) :
    (pixelMaskScheme shape).enc mask plain = PMF.pure (maskPixelTensor mask plain) := by rfl

/-- Decryption in `pixelMaskScheme` applies `maskPixelTensor` with the same secret mask. -/
@[simp] theorem pixelMaskScheme_dec (shape : ImageShape) (mask cipher : PixelTensor shape) :
    (pixelMaskScheme shape).dec mask cipher = maskPixelTensor mask cipher := by rfl

/-- Masked-image distribution generated from an arbitrary (possibly non-uniform) mask distribution
`keyDist` applied via bitwise XOR to `plain` (§4.2, §5). -/
noncomputable def approxMaskedDist {shape : ImageShape}
    (keyDist : PMF (PixelTensor shape)) (plain : PixelTensor shape) :
    PMF (PixelTensor shape) :=
  keyDist.map (fun mask ↦ maskPixelTensor mask plain)

/-- Explicit `PMF.map` formula for `approxMaskedDist`. -/
theorem approxMaskedDist_eq_map {shape : ImageShape}
    (keyDist : PMF (PixelTensor shape)) (plain : PixelTensor shape) :
    approxMaskedDist keyDist plain = keyDist.map (fun mask ↦ maskPixelTensor mask plain) := by rfl

/-- Ciphertext distribution obtained by XOR-masking `plain` with a uniform secret mask and then
passing the masked image through a deterministic encoder `encoder` (§3, §4.2). -/
noncomputable def maskedEncoderCiphertextDist {shape : ImageShape} {Z : Type*}
    (encoder : PixelTensor shape → Z) (plain : PixelTensor shape) : PMF Z :=
  ((pixelMaskScheme shape).ciphertextDist plain).map encoder

/-- Explicit `PMF.map` formula for `maskedEncoderCiphertextDist`. -/
theorem maskedEncoderCiphertextDist_eq_map {shape : ImageShape} {Z : Type*}
    (encoder : PixelTensor shape → Z) (plain : PixelTensor shape) :
    maskedEncoderCiphertextDist encoder plain =
      ((pixelMaskScheme shape).ciphertextDist plain).map encoder := by rfl

/-- Ciphertext distribution obtained by XOR-masking `plain` with an arbitrary mask distribution
`keyDist` and then applying a deterministic encoder `encoder` (§3, §4.2, §5). -/
noncomputable def approxMaskedEncoderDist {shape : ImageShape} {Z : Type*}
    (keyDist : PMF (PixelTensor shape)) (encoder : PixelTensor shape → Z)
    (plain : PixelTensor shape) : PMF Z :=
  (approxMaskedDist keyDist plain).map encoder

/-- Explicit `PMF.map` formula for `approxMaskedEncoderDist`. -/
theorem approxMaskedEncoderDist_eq_map {shape : ImageShape} {Z : Type*}
    (keyDist : PMF (PixelTensor shape)) (encoder : PixelTensor shape → Z)
    (plain : PixelTensor shape) :
    approxMaskedEncoderDist keyDist encoder plain = (approxMaskedDist keyDist plain).map encoder :=
  by rfl

/-! ### Real-Valued Image Tensors and CNN Autoencoder Layers -/

/-- Real-valued 3D image/feature-map tensor of spatial size `H × W` and `C` channels (§3). -/
abbrev ImageTensor (H W C : ℕ) : Type :=
  Fin H × Fin W × Fin C → ℝ

/-- Parameters of a 2D multi-channel convolutional layer with kernel spatial size
`(kh + 1) × (kw + 1)`, `cIn` input channels, and `cOut` output channels (§3). -/
@[ext]
structure Conv2DKernel (kh kw cOut cIn : ℕ) where
  /-- Filter weights indexed by kernel offset `(u, v)`, output channel, and input channel. -/
  weight : Fin (kh + 1) → Fin (kw + 1) → Fin cOut → Fin cIn → ℝ
  /-- Per-output-channel additive bias. -/
  bias : Fin cOut → ℝ

/-- 2D discrete multi-channel convolution with kernel size `(kh + 1) × (kw + 1)` mapping an
`(h + kh) × (w + kw) × cIn` tensor to an `h × w × cOut` tensor (§3). -/
def conv2D {h w kh kw cIn cOut : ℕ} (K : Conv2DKernel kh kw cOut cIn)
    (x : ImageTensor (h + kh) (w + kw) cIn) : ImageTensor h w cOut :=
  fun ⟨r, col, o⟩ ↦
    (∑ u : Fin (kh + 1), ∑ v : Fin (kw + 1), ∑ c : Fin cIn,
      K.weight u v o c *
        x (⟨r.val + u.val, by omega⟩, ⟨col.val + v.val, by omega⟩, c)) + K.bias o

/-- Pointwise evaluation of `conv2D`. -/
theorem conv2D_apply {h w kh kw cIn cOut : ℕ} (K : Conv2DKernel kh kw cOut cIn)
    (x : ImageTensor (h + kh) (w + kw) cIn) (r : Fin h) (col : Fin w) (o : Fin cOut) :
    conv2D K x (r, col, o) =
      (∑ u : Fin (kh + 1), ∑ v : Fin (kw + 1), ∑ c : Fin cIn,
        K.weight u v o c *
          x (⟨r.val + u.val, by omega⟩, ⟨col.val + v.val, by omega⟩, c)) + K.bias o := by rfl

/-- Componentwise ReLU activation on an image tensor, directly instantiating
`TauCeti.Neuromanifold.reluActivation` (§3). -/
def reluLayer {H W C : ℕ} (x : ImageTensor H W C) : ImageTensor H W C :=
  TauCeti.Neuromanifold.reluActivation () x

/-- Pointwise evaluation of `reluLayer`. -/
@[simp] theorem reluLayer_apply {H W C : ℕ} (x : ImageTensor H W C)
    (idx : Fin H × Fin W × Fin C) :
    reluLayer x idx = max 0 (x idx) :=
  TauCeti.Neuromanifold.reluActivation_apply () x idx

/-- Fully connected (dense) affine layer, directly instantiating `TauCeti.Neuromanifold.dense`
(§3). -/
def denseLayer {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ)
    (x : ι → ℝ) : ο → ℝ :=
  TauCeti.Neuromanifold.dense (W, b) x

/-- Coordinate evaluation of `denseLayer`. -/
theorem denseLayer_apply {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ)
    (x : ι → ℝ) (i : ο) :
    denseLayer W b x i = ∑ j : ι, W i j * x j + b i :=
  TauCeti.Neuromanifold.dense_apply_apply W b x i

/-- Bounds a block-indexed spatial coordinate `s * r + u` inside `Fin (s * n)`. -/
theorem poolIdx_lt {s n : ℕ} (r : Fin n) (u : Fin s) : s * r.val + u.val < s * n := by
  have hr : r.val + 1 ≤ n := r.isLt
  calc
    s * r.val + u.val < s * r.val + s := Nat.add_lt_add_left u.isLt _
    _ = s * (r.val + 1) := by rw [Nat.mul_succ]
    _ ≤ s * n := Nat.mul_le_mul_left s hr

/-- The `s × s` pooling window index set is nonempty whenever `0 < s`. -/
theorem poolWindow_nonempty {s : ℕ} (hs : 0 < s) :
    (Finset.univ : Finset (Fin s × Fin s)).Nonempty :=
  ⟨(⟨0, hs⟩, ⟨0, hs⟩), Finset.mem_univ _⟩

/-- 2D max-pooling layer with spatial stride and window size `s × s` (`0 < s`), reducing spatial
dimensions from `(s * h) × (s * w)` to `h × w` while preserving channels (§3, Fig. 2). -/
def maxPool2D {s h w c : ℕ} (hs : 0 < s)
    (x : ImageTensor (s * h) (s * w) c) : ImageTensor h w c :=
  fun ⟨r, col, ch⟩ ↦
    Finset.univ.sup' (poolWindow_nonempty hs) fun p : Fin s × Fin s ↦
      x (⟨s * r.val + p.1.val, poolIdx_lt r p.1⟩,
         ⟨s * col.val + p.2.val, poolIdx_lt col p.2⟩, ch)

/-- Pointwise evaluation of `maxPool2D` as a window supremum. -/
theorem maxPool2D_apply {s h w c : ℕ} (hs : 0 < s)
    (x : ImageTensor (s * h) (s * w) c) (r : Fin h) (col : Fin w) (ch : Fin c) :
    maxPool2D hs x (r, col, ch) =
      Finset.univ.sup' (poolWindow_nonempty hs) fun p : Fin s × Fin s ↦
        x (⟨s * r.val + p.1.val, poolIdx_lt r p.1⟩,
           ⟨s * col.val + p.2.val, poolIdx_lt col p.2⟩, ch) := by rfl

/-- 2D nearest-neighbor upsampling layer with spatial factor `s × s`, expanding spatial
dimensions from `h × w` to `(s * h) × (s * w)` while preserving channels (§3, Fig. 2). -/
def upsample2D {s h w c : ℕ}
    (x : ImageTensor h w c) : ImageTensor (s * h) (s * w) c :=
  fun ⟨r, col, ch⟩ ↦
    x (⟨r.val / s, Nat.div_lt_of_lt_mul r.isLt⟩, ⟨col.val / s, Nat.div_lt_of_lt_mul col.isLt⟩, ch)

/-- Pointwise evaluation of `upsample2D`. -/
theorem upsample2D_apply {s h w c : ℕ}
    (x : ImageTensor h w c) (r : Fin (s * h)) (col : Fin (s * w)) (ch : Fin c) :
    upsample2D x (r, col, ch) =
      x (⟨r.val / s, Nat.div_lt_of_lt_mul r.isLt⟩,
        ⟨col.val / s, Nat.div_lt_of_lt_mul col.isLt⟩, ch) := by rfl

/-! ### Autoencoder Pairs, MSE Loss, and Transmission Time -/

/-- Encoder–decoder autoencoder pair mapping between input space `X` and latent space `Z` (§3). -/
@[ext]
structure Autoencoder (X Z : Type*) where
  /-- Encoder mapping an input into the latent space. -/
  encode : X → Z
  /-- Decoder reconstructing an input approximation from the latent space. -/
  decode : Z → X

/-- Full encode-then-decode reconstruction map of an autoencoder (§3). -/
def Autoencoder.reconstruct {X Z : Type*} (ae : Autoencoder X Z) (x : X) : X :=
  ae.decode (ae.encode x)

/-- Evaluation of `Autoencoder.reconstruct`. -/
theorem Autoencoder.reconstruct_apply {X Z : Type*} (ae : Autoencoder X Z) (x : X) :
    ae.reconstruct x = ae.decode (ae.encode x) := by rfl

/-- Symmetric masked autoencoder combining pixel-wise XOR masking with an encoder–decoder pair
(§1, §3). -/
@[ext]
structure MaskedAutoencoder (shape : ImageShape) (Z : Type*) where
  /-- Underlying autoencoder operating between masked image tensors and compressed latent codes. -/
  autoencoder : Autoencoder (PixelTensor shape) Z

/-- Sender-side encryption: XOR-mask `plain` with secret key `mask`, then encode into latent
space `Z` (§1, §3). -/
def MaskedAutoencoder.encrypt {shape : ImageShape} {Z : Type*}
    (mae : MaskedAutoencoder shape Z) (mask plain : PixelTensor shape) : Z :=
  mae.autoencoder.encode (maskPixelTensor mask plain)

/-- Evaluation of `MaskedAutoencoder.encrypt`. -/
theorem MaskedAutoencoder.encrypt_apply {shape : ImageShape} {Z : Type*}
    (mae : MaskedAutoencoder shape Z) (mask plain : PixelTensor shape) :
    mae.encrypt mask plain = mae.autoencoder.encode (maskPixelTensor mask plain) := by rfl

/-- Symmetric receiver-side decryption: decode `cipher` from latent space `Z`, then remove the
secret key `mask` via XOR (§1, §3). -/
def MaskedAutoencoder.decrypt {shape : ImageShape} {Z : Type*}
    (mae : MaskedAutoencoder shape Z) (mask : PixelTensor shape) (cipher : Z) :
    PixelTensor shape :=
  maskPixelTensor mask (mae.autoencoder.decode cipher)

/-- Evaluation of `MaskedAutoencoder.decrypt`. -/
theorem MaskedAutoencoder.decrypt_apply {shape : ImageShape} {Z : Type*}
    (mae : MaskedAutoencoder shape Z) (mask : PixelTensor shape) (cipher : Z) :
    mae.decrypt mask cipher = maskPixelTensor mask (mae.autoencoder.decode cipher) := by rfl

/-- Direct unmasked decoder output from a latent ciphertext (§3). -/
def MaskedAutoencoder.decryptDirect {shape : ImageShape} {Z : Type*}
    (mae : MaskedAutoencoder shape Z) (cipher : Z) : PixelTensor shape :=
  mae.autoencoder.decode cipher

/-- Evaluation of `MaskedAutoencoder.decryptDirect`. -/
theorem MaskedAutoencoder.decryptDirect_apply {shape : ImageShape} {Z : Type*}
    (mae : MaskedAutoencoder shape Z) (cipher : Z) :
    mae.decryptDirect cipher = mae.autoencoder.decode cipher := by rfl

/-- Mean Squared Error (MSE) loss between two real-valued finite-dimensional tensors (§3). -/
noncomputable def imageMSE {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  (∑ i : ι, (x i - y i) ^ 2) / (Fintype.card ι : ℝ)

/-- Explicit sum-over-cardinality formula for `imageMSE`. -/
theorem imageMSE_eq_sum_div {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    imageMSE x y = (∑ i : ι, (x i - y i) ^ 2) / (Fintype.card ι : ℝ) := by rfl

/-- Dataset-averaged autoencoder MSE training objective, wired directly to
`Cslib.MachineLearning.empiricalRisk` (§3). -/
noncomputable def autoencoderEmpiricalMSE {ι : Type*} [Fintype ι] {Z : Type*} {m : ℕ}
    (dataset : Fin m → (ι → ℝ)) (ae : Autoencoder (ι → ℝ) Z) : ℝ :=
  Cslib.MachineLearning.empiricalRisk
    (fun (model : Autoencoder (ι → ℝ) Z) (x : ι → ℝ) ↦ imageMSE (model.reconstruct x) x)
    dataset ae

/-- Explicit average formula for `autoencoderEmpiricalMSE`. -/
theorem autoencoderEmpiricalMSE_eq_sum_div {ι : Type*} [Fintype ι] {Z : Type*} {m : ℕ}
    (dataset : Fin m → (ι → ℝ)) (ae : Autoencoder (ι → ℝ) Z) :
    autoencoderEmpiricalMSE dataset ae =
      (∑ i : Fin m, imageMSE (ae.reconstruct (dataset i)) (dataset i)) / (m : ℝ) :=
  Cslib.MachineLearning.empiricalRisk_eq_sum_div _ dataset ae

/-- Transmission time in microseconds for sending `numImages` images of `bitsPerImage` bits each
over a communication link of rate `bandwidthBitsPerSec` bits per second (§4.2). -/
noncomputable def transmissionTimeMicros (numImages bitsPerImage : ℕ)
    (bandwidthBitsPerSec : ℝ) : ℝ :=
  ((numImages * bitsPerImage : ℕ) : ℝ) / bandwidthBitsPerSec * (10 : ℝ) ^ 6

/-- Explicit formula for `transmissionTimeMicros`. -/
theorem transmissionTimeMicros_eq (numImages bitsPerImage : ℕ) (bandwidthBitsPerSec : ℝ) :
    transmissionTimeMicros numImages bitsPerImage bandwidthBitsPerSec =
      ((numImages * bitsPerImage : ℕ) : ℝ) / bandwidthBitsPerSec * (10 : ℝ) ^ 6 := by rfl

end Papers.arxiv_2504_00497
