module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pericle Perazzo, Massimiliano Mattei,
   Giuseppe Anastasi, Marco Avvenuti, Gianluca Dini, Giuseppe Lettieri, Carlo Vallati, "JPEGs
   Just Got Snipped: Croppable Signatures Against Deepfake Images", arXiv:2512.01845,
   https://arxiv.org/abs/2512.01845, DOI: https://doi.org/10.1109/IJCNN64981.2025.11227387.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01845.Defs
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Croppable BLS Signatures: Correctness, Uniqueness, Multi-Cropping, and Size Complexity

Formalizes the deterministic, algebraic, random-oracle completeness, canonical uniqueness,
sequential cropping, and signature-size complexity claims of Section 3 (`sec:proposed_method`) and
Section 5 (`sec:evaluation` baseline comparison) of Perazzo et al., *"JPEGs Just Got Snipped:
Croppable Signatures Against Deepfake Images"* (`arXiv:2512.01845`).

## Main results

* `Papers.arxiv_2512_01845.imageBlockMessages_nodup`,
  `Papers.arxiv_2512_01845.croppedBlockMessages_nodup`: pairwise distinctness of BLS-signed
  block messages within every full or cropped image (`main.tex:205-206`).
* `Papers.arxiv_2512_01845.verifyWithOracle_cropFullSignature`: algebraic correctness of
  `Sign`/`Crop`/`Verify` for any block-aligned cropping rectangle (`main.tex:39, 76, 240`).
* `Papers.arxiv_2512_01845.verifyPairingWithOracleMul_eq_verifyPairingWithOracle`,
  `Papers.arxiv_2512_01845.verifyWithOracleMul_cropFullSignature`: exact equivalence with
  multiplicative target-group verification `e(S'', P₂) = ∏ e(H(i | j | x_{ij}), pk)`
  (`main.tex:169, 237`).
* `Papers.arxiv_2512_01845.romVerify_romSign_crop`: full random-oracle completeness under
  `Cslib.Crypto.Protocols.ROMSignature.oracle` and any correct base signature scheme
  (`main.tex:240`).
* `Papers.arxiv_2512_01845.cropFullSignature_compose`,
  `Papers.arxiv_2512_01845.verifyWithOracle_sequential_crop`: sequential / nested cropping
  compatibility from the full signature (`main.tex:160`).
* `Papers.arxiv_2512_01845.aggBlockSig_unique`: canonical uniqueness of the aggregated block
  signature `S'' ∈ G₁` (`main.tex:237`), via `PairingGroupFamily.pair_right_generator_injective`.
* `Papers.arxiv_2512_01845.singleBlock_verifyPairing_iff_bls`: exact specialization of `1 × 1`
  crop verification to standard BLS verification (`main.tex:204`).
* `Papers.arxiv_2512_01845.encodedCroppedSigBitLength_le_const`,
  `Papers.arxiv_2512_01845.encodedFullSigBitLength_le_linear`,
  `Papers.arxiv_2512_01845.croppedSig_strictly_fewer_blockSigs_than_johnson`: `O(1)` cropped
  signature size vs. `O(h * w)` full signature size and Johnson et al.'s linear cropped signatures
  (`main.tex:40, 77, 123, 128, 162, 231-232, 296-299`).
-/

public section

namespace Papers.arxiv_2512_01845

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability

/-! ### Pairwise distinctness of BLS-signed block messages (`main.tex:205-206`) -/

/-- The coordinate-to-message map `(i, j) ↦ encodeBlockMsg (i + 1) (j + 1) (img i j)` is
injective, so an ephemeral BLS key never signs the same message twice within an image
(`main.tex:205-206`). -/
theorem imageBlockMsg_injective {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool)) :
    Function.Injective fun p : Fin h × Fin w =>
      encodeBlockMsg (p.1.1 + 1) (p.2.1 + 1) (img p.1 p.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  obtain ⟨hi, hj, _⟩ := encodeBlockMsg_injective heq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The coordinate-to-message map `(a, b) ↦ encodeBlockMsg (r.i₁ + a) (r.j₁ + b) (cropped a b)`
is injective over any cropping rectangle `r`. -/
theorem croppedBlockMsg_injective {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    Function.Injective fun p : Fin r.croppedHeight × Fin r.croppedWidth =>
      encodeBlockMsg (r.i₁ + p.1.1) (r.j₁ + p.2.1) (cropped p.1 p.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  obtain ⟨ha, hb, _⟩ := encodeBlockMsg_injective heq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-! ### Algebraic correctness and multiplicative target-group equivalence (`main.tex:237, 240`) -/

section AlgebraicCorrectness

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Core bilinear aggregation identity: pairing an aggregated signature `∑ k • H_{a,b}` with `P₂`
equals `∑ e(H_{a,b}, k • P₂)`. -/
private theorem pair_sum_smul_eq_sum_pair_smul {α β : Type*} [Fintype α] [Fintype β]
    (k : ZMod (P.G₀.order d)) (f : α → β → P.G₀.Carrier d) :
    P.pair d (∑ a : α, ∑ b : β, k • f a b) (P.G₁.generator d) =
      ∑ a : α, ∑ b : β, P.pair d (f a b) (k • P.G₁.generator d) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]

/-- Pairing verification succeeds on any cropped signature produced by `Sign` followed by `Crop`
(`main.tex:237, 240`). -/
theorem verifyPairingWithOracle_cropFullSignature {BaseSig : Type*} {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool)) (r : CropRect h w) :
    verifyPairingWithOracle P d H r (cropMatrix img r)
      (cropFullSignature P d (signWithOracle P d H k headerSig img) r).ephemeralPk
      (cropFullSignature P d (signWithOracle P d H k headerSig img) r).aggBlockSig = true := by
  rw [verifyPairingWithOracle_eq_true_iff]
  simp only [cropFullSignature_ephemeralPk, cropFullSignature_aggBlockSig,
    signWithOracle_ephemeralPk, signWithOracle_blockSigs, cropMatrix_apply]
  have hcoord : ∀ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
      encodeBlockMsg ((r.rowIdx a).1 + 1) ((r.colIdx b).1 + 1) (img (r.rowIdx a) (r.colIdx b)) =
        encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (img (r.rowIdx a) (r.colIdx b)) := by
    intro a b
    rw [r.rowIdx_oneBased a, r.colIdx_oneBased b]
  simp only [hcoord, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]

/-- **Algebraic correctness of `Sign`, `Crop`, and `Verify`** (`main.tex:39, 76, 240`): whenever
the base signature `headerSig` verifies `w | h | pk` under `PK`, the cropped signature produced
by `cropFullSignature` verifies on `cropMatrix img r` for every block-aligned rectangle `r`. -/
theorem verifyWithOracle_cropFullSignature {BasePK BaseSig : Type*} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (H : List Bool → P.G₀.Carrier d) (PK : BasePK) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool)) (r : CropRect h w)
    (hbase : baseVerify PK
      (encodeHeaderMsg w h (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d)))
      headerSig = true) :
    verifyWithOracle P d baseVerify H PK r (cropMatrix img r)
      (cropFullSignature P d (signWithOracle P d H k headerSig img) r) = true := by
  rw [verifyWithOracle_eq_true_iff]
  refine ⟨?_, verifyPairingWithOracle_cropFullSignature P d H k headerSig img r⟩
  simp only [cropFullSignature_ephemeralPk, cropFullSignature_headerSig,
    signWithOracle_ephemeralPk, signWithOracle_headerSig]
  exact hbase

/-- Exact equivalence between the multiplicative target-group pairing equation
`e(S'', P₂) = ∏_{a,b} e(H(i₁ + a | j₁ + b | x_{a,b}), pk)` (`main.tex:237`) and the additive
pairing equation in `P.GT.Carrier d`. -/
theorem verifyPairingWithOracleMul_eq_verifyPairingWithOracle {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (ephemeralPk : P.G₁.Carrier d) (aggBlockSig : P.G₀.Carrier d) :
    verifyPairingWithOracleMul P d H r cropped ephemeralPk aggBlockSig =
      verifyPairingWithOracle P d H r cropped ephemeralPk aggBlockSig := by
  apply Bool.eq_iff_iff.mpr
  rw [verifyPairingWithOracleMul_eq_true_iff, verifyPairingWithOracle_eq_true_iff]
  have hprod :
      (∏ a : Fin r.croppedHeight, ∏ b : Fin r.croppedWidth,
        Multiplicative.ofAdd
          (P.pair d (H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b))) ephemeralPk)) =
      Multiplicative.ofAdd
        (∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
          P.pair d (H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b))) ephemeralPk) := by
    simp only [ofAdd_sum]
  rw [hprod]
  exact Multiplicative.ofAdd.injective.eq_iff

/-- **Correctness in multiplicative target-group notation** (`main.tex:169, 237, 240`). -/
theorem verifyWithOracleMul_cropFullSignature {BasePK BaseSig : Type*} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (H : List Bool → P.G₀.Carrier d) (PK : BasePK) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool)) (r : CropRect h w)
    (hbase : baseVerify PK
      (encodeHeaderMsg w h (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d)))
      headerSig = true) :
    verifyWithOracleMul P d baseVerify H PK r (cropMatrix img r)
      (cropFullSignature P d (signWithOracle P d H k headerSig img) r) = true := by
  rw [verifyWithOracleMul_eq_true_iff,
    verifyPairingWithOracleMul_eq_verifyPairingWithOracle]
  exact (verifyWithOracle_eq_true_iff P d baseVerify H PK r _ _).mp
    (verifyWithOracle_cropFullSignature P d baseVerify H PK k headerSig img r hbase)

/-! ### Random-oracle model completeness (`main.tex:240`) -/

/-- **Random-oracle model completeness** (`main.tex:240`): for any correct base signature scheme
`base`, supported key pair `(PK, K)`, image `img`, initial random-oracle cache `cache`, full
signature produced by `romSign`, and arbitrary cropping rectangle `r`, every outcome of `romVerify`
on the cropped image and cropped signature against the shared random-oracle cache returns `true`.
-/
theorem romVerify_romSign_crop {BasePK BaseSK BaseSig : Type} [Fintype (P.G₀.Carrier d)]
    {base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig}
    (hcorrect : base.Correct)
    {keys : BasePK × BaseSK} (hkeys : keys ∈ (ProbComp.eval base.keyGen).support)
    (img : ImageGrid (List Bool))
    (cache : List (List Bool × P.G₀.Carrier d))
    {signed : FullSignature P d BaseSig img.height img.width ×
      List (List Bool × P.G₀.Carrier d)}
    (hsigned : signed ∈ ((romSign P d base keys.2 img).run cache).support)
    (r : CropRect img.height img.width)
    {verified : Bool × List (List Bool × P.G₀.Carrier d)}
    (hverified : verified ∈ ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
      (romVerify P d base.verify keys.1 r (cropMatrix img.blocks r)
        (cropFullSignature P d signed.1 r))).run signed.2).support) :
    verified.1 = true := by
  obtain ⟨k, sPrime, hashesS, hsPrime, hpk, hhdr, hblocks, hlookS, _⟩ :=
    mem_support_romSign P d base keys.2 img hsigned
  obtain ⟨hpresV, hashesV, hlookV, hres⟩ :=
    mem_support_romVerify P d (ROMSignature.oracle (P.G₀.Carrier d))
      (fun c q => c.lookup q)
      (fun _ _ _ _ _ hr hl => mem_support_romOracle_preserve P d hr hl)
      (fun _ _ _ hr => (mem_support_romOracle_lookup P d hr).2)
      base.verify keys.1 r (cropMatrix img.blocks r) (cropFullSignature P d signed.1 r) hverified
  rw [hres, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp only [cropFullSignature_ephemeralPk, cropFullSignature_headerSig, hpk, hhdr]
    exact hcorrect keys hkeys _ sPrime hsPrime
  · have hhashEq : ∀ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
        hashesV a b = hashesS (r.rowIdx a) (r.colIdx b) := by
      intro a b
      have h1 := hpresV _ _ (hlookS (r.rowIdx a) (r.colIdx b))
      have h2 := hlookV a b
      rw [cropMatrix_apply, ← r.rowIdx_oneBased a, ← r.colIdx_oneBased b] at h2
      exact Option.some.inj (h2.symm.trans h1)
    simp only [cropFullSignature_ephemeralPk, cropFullSignature_aggBlockSig, hpk, hblocks,
      hhashEq]
    exact pair_sum_smul_eq_sum_pair_smul P d (k : ZMod (P.G₀.order d))
      (fun a b => hashesS (r.rowIdx a) (r.colIdx b))

/-! ### Sequential / nested cropping (`main.tex:160`) -/

/-- **Sequential cropping compatibility** (`main.tex:160`): given the full signature, cropping to
`r₁` and then selecting a sub-rectangle `r₂` yields the same aggregated cropped signature as
cropping directly to `r₁.compose r₂`. -/
theorem cropFullSignature_compose {BaseSig : Type*} {h w : ℕ}
    (fullSig : FullSignature P d BaseSig h w) (r₁ : CropRect h w)
    (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth) :
    cropFullSignature P d fullSig (r₁.compose r₂) =
      { ephemeralPk := fullSig.ephemeralPk
        headerSig := fullSig.headerSig
        aggBlockSig := ∑ a : Fin r₂.croppedHeight, ∑ b : Fin r₂.croppedWidth,
          fullSig.blockSigs (r₁.rowIdx (r₂.rowIdx a)) (r₁.colIdx (r₂.colIdx b)) } := by
  ext
  · exact cropFullSignature_ephemeralPk P d fullSig (r₁.compose r₂)
  · exact cropFullSignature_headerSig P d fullSig (r₁.compose r₂)
  · rw [cropFullSignature_aggBlockSig]
    refine Fintype.sum_equiv (Fin.castOrderIso (r₁.compose_croppedHeight r₂)).toEquiv _ _
      fun a => ?_
    refine Fintype.sum_equiv (Fin.castOrderIso (r₁.compose_croppedWidth r₂)).toEquiv _ _
      fun b => ?_
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
      CropRect.rowIdx_compose, CropRect.colIdx_compose]

/-- A sequentially cropped image verifies under the composed cropped signature (`main.tex:160`). -/
theorem verifyWithOracle_sequential_crop {BasePK BaseSig : Type*} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (H : List Bool → P.G₀.Carrier d) (PK : BasePK) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool))
    (r₁ : CropRect h w) (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth)
    (hbase : baseVerify PK
      (encodeHeaderMsg w h (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d)))
      headerSig = true) :
    verifyWithOracle P d baseVerify H PK (r₁.compose r₂)
      (cropMatrix img (r₁.compose r₂))
      (cropFullSignature P d (signWithOracle P d H k headerSig img) (r₁.compose r₂)) = true :=
  verifyWithOracle_cropFullSignature P d baseVerify H PK k headerSig img (r₁.compose r₂) hbase

/-! ### Canonical uniqueness of the aggregated block signature (`main.tex:237`) -/

/-- **Uniqueness of the aggregated block signature `S''`** (`main.tex:237`): for fixed
`(H, r, cropped, ephemeralPk)`, at most one element `S'' ∈ G₁` satisfies the pairing verification
equation, by non-degeneracy of the pairing (`PairingGroupFamily.pair_right_generator_injective`).
-/
theorem aggBlockSig_unique {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (ephemeralPk : P.G₁.Carrier d) (s₁ s₂ : P.G₀.Carrier d)
    (h₁ : verifyPairingWithOracle P d H r cropped ephemeralPk s₁ = true)
    (h₂ : verifyPairingWithOracle P d H r cropped ephemeralPk s₂ = true) :
    s₁ = s₂ := by
  rw [verifyPairingWithOracle_eq_true_iff] at h₁ h₂
  exact P.pair_right_generator_injective d (h₁.trans h₂.symm)

/-! ### Exact `1 × 1` specialization to standard BLS verification (`main.tex:204`) -/

/-- On a `1 × 1` cropping rectangle (`i₁ = i₂`, `j₁ = j₂`), `verifyPairingWithOracle` coincides
identically with the single-message BLS verification equation
`e(S'', P₂) = e(H(i₁ | j₁ | x), pk)` (`main.tex:204, 237`). -/
theorem singleBlock_verifyPairing_iff_bls {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (r : CropRect h w)
    (hh : r.i₁ = r.i₂) (hw : r.j₁ = r.j₂)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (ephemeralPk : P.G₁.Carrier d) (aggBlockSig : P.G₀.Carrier d) :
    verifyPairingWithOracle P d H r cropped ephemeralPk aggBlockSig = true ↔
      P.pair d aggBlockSig (P.G₁.generator d) =
        P.pair d
          (H (encodeBlockMsg r.i₁ r.j₁
            (cropped ⟨0, r.croppedHeight_pos⟩ ⟨0, r.croppedWidth_pos⟩)))
          ephemeralPk := by
  rw [verifyPairingWithOracle_eq_true_iff]
  have hrH : r.croppedHeight = 1 := by have := r.croppedHeight_add_i₁; omega
  have hrW : r.croppedWidth = 1 := by have := r.croppedWidth_add_j₁; omega
  have hsum :
      (∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
        P.pair d (H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b))) ephemeralPk) =
      P.pair d
        (H (encodeBlockMsg r.i₁ r.j₁
          (cropped ⟨0, r.croppedHeight_pos⟩ ⟨0, r.croppedWidth_pos⟩)))
        ephemeralPk := by
    rw [Finset.sum_eq_single ⟨0, r.croppedHeight_pos⟩]
    · rw [Finset.sum_eq_single ⟨0, r.croppedWidth_pos⟩]
      · simp
      · intro b _ hb; exact absurd (Fin.ext (by omega)) hb
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha; exact absurd (Fin.ext (by omega)) ha
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]

end AlgebraicCorrectness

/-! ### Signature size complexity and comparison with Johnson et al. (`main.tex:40, 231, 298`) -/

section SizeComplexity

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Number of `G₁` block signatures stored in a full signature of an `h × w` image: `h * w`
(`main.tex:123, 162`). -/
def fullSigBlockCount {BaseSig : Type*} {h w : ℕ}
    (_ : FullSignature P d BaseSig h w) : ℕ :=
  Fintype.card (Fin h × Fin w)

/-- Number of `G₁` block signatures stored in a cropped signature: always `1`, independent of
image dimensions and crop size (`main.tex:40, 77, 231-232`). -/
def croppedSigBlockCount {BaseSig : Type*}
    (_ : CroppedSignature P d BaseSig) : ℕ :=
  1

/-- Number of individual block signatures stored in a Johnson et al. non-aggregating cropped
signature: `r.croppedHeight * r.croppedWidth` (`main.tex:296-299`). -/
def johnsonCroppedBlockCount {BaseSig : Type*} {h w : ℕ} {r : CropRect h w}
    (_ : JohnsonCroppedSignature BaseSig h w r) : ℕ :=
  Fintype.card (Fin r.croppedHeight × Fin r.croppedWidth)

/-- Total serialized bit length of a full signature `(pk, S', {S_{ij}})` under a base-signature
encoding `encBase`. -/
def encodedFullSigBitLength {BaseSig : Type*} {h w : ℕ}
    (encBase : BaseSig → List Bool) (fullSig : FullSignature P d BaseSig h w) : ℕ :=
  (P.G₁.encode d fullSig.ephemeralPk).length +
    (encBase fullSig.headerSig).length +
    ∑ i : Fin h, ∑ j : Fin w, (P.G₀.encode d (fullSig.blockSigs i j)).length

/-- Total serialized bit length of a cropped signature `(pk, S', S'')` under a base-signature
encoding `encBase`. -/
def encodedCroppedSigBitLength {BaseSig : Type*}
    (encBase : BaseSig → List Bool) (croppedSig : CroppedSignature P d BaseSig) : ℕ :=
  (P.G₁.encode d croppedSig.ephemeralPk).length +
    (encBase croppedSig.headerSig).length +
    (P.G₀.encode d croppedSig.aggBlockSig).length

/-- Full signature block count is `h * w`, linear in the image block count (`main.tex:123`). -/
theorem fullSigBlockCount_eq {BaseSig : Type*} {h w : ℕ}
    (fullSig : FullSignature P d BaseSig h w) :
    fullSigBlockCount P d fullSig = h * w := by
  simp [fullSigBlockCount]

/-- Cropped signature block count is `1` (`O(1)`), independent of both full image dimensions
`(h, w)` and cropping rectangle `r` (`main.tex:231-232`). -/
theorem croppedSigBlockCount_eq_one {BaseSig : Type*}
    (croppedSig : CroppedSignature P d BaseSig) :
    croppedSigBlockCount P d croppedSig = 1 := by rfl

/-- Johnson et al.'s non-aggregating cropped signature stores `r.blockCount` individual block
signatures (`main.tex:298`). -/
theorem johnsonCroppedBlockCount_eq {BaseSig : Type*} {h w : ℕ} {r : CropRect h w}
    (jSig : JohnsonCroppedSignature BaseSig h w r) :
    johnsonCroppedBlockCount jSig = r.blockCount := by
  exact r.card_prod_eq_blockCount

/-- Whenever the cropped rectangle contains at least two blocks (`2 ≤ r.blockCount`), our
aggregated cropped signature carries strictly fewer block signatures than Johnson et al.'s
construction (`main.tex:120-121, 298, 311`). -/
theorem croppedSig_strictly_fewer_blockSigs_than_johnson {BaseSig : Type*} {h w : ℕ}
    {r : CropRect h w} (croppedSig : CroppedSignature P d BaseSig)
    (jSig : JohnsonCroppedSignature BaseSig h w r) (h2 : 2 ≤ r.blockCount) :
    croppedSigBlockCount P d croppedSig < johnsonCroppedBlockCount jSig := by
  rw [croppedSigBlockCount_eq_one, johnsonCroppedBlockCount_eq]
  omega

/-- **Constant `O(1)` cropped signature bit-length bound** (`main.tex:40, 77, 231-232`): when
group elements in `G₁`, `G₂` and base signatures have bit-length bounds `B₀, B₁, B_base`, the
serialized cropped signature has bit length at most `B₁ + B_base + B₀`, independent of `h`, `w`,
and `r`. -/
theorem encodedCroppedSigBitLength_le_const {BaseSig : Type*}
    (encBase : BaseSig → List Bool) {B₀ B₁ B_base : ℕ}
    (hB₀ : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ B₀)
    (hB₁ : ∀ y : P.G₁.Carrier d, (P.G₁.encode d y).length ≤ B₁)
    (hBase : ∀ s : BaseSig, (encBase s).length ≤ B_base)
    (croppedSig : CroppedSignature P d BaseSig) :
    encodedCroppedSigBitLength P d encBase croppedSig ≤ B₁ + B_base + B₀ := by
  unfold encodedCroppedSigBitLength
  have h1 := hB₁ croppedSig.ephemeralPk
  have h2 := hBase croppedSig.headerSig
  have h3 := hB₀ croppedSig.aggBlockSig
  omega

/-- **Linear `O(h * w)` full signature bit-length bound** (`main.tex:123, 162`): the serialized
full signature has bit length at most `B₁ + B_base + (h * w) * B₀`. -/
theorem encodedFullSigBitLength_le_linear {BaseSig : Type*} {h w : ℕ}
    (encBase : BaseSig → List Bool) {B₀ B₁ B_base : ℕ}
    (hB₀ : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ B₀)
    (hB₁ : ∀ y : P.G₁.Carrier d, (P.G₁.encode d y).length ≤ B₁)
    (hBase : ∀ s : BaseSig, (encBase s).length ≤ B_base)
    (fullSig : FullSignature P d BaseSig h w) :
    encodedFullSigBitLength P d encBase fullSig ≤ B₁ + B_base + (h * w) * B₀ := by
  unfold encodedFullSigBitLength
  have h1 := hB₁ fullSig.ephemeralPk
  have h2 := hBase fullSig.headerSig
  have hsum : (∑ i : Fin h, ∑ j : Fin w, (P.G₀.encode d (fullSig.blockSigs i j)).length) ≤
      (h * w) * B₀ := by
    calc ∑ i : Fin h, ∑ j : Fin w, (P.G₀.encode d (fullSig.blockSigs i j)).length
        ≤ ∑ _i : Fin h, ∑ _j : Fin w, B₀ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hB₀ _
      _ = (h * w) * B₀ := by
          simp [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
  omega

end SizeComplexity

end Papers.arxiv_2512_01845
