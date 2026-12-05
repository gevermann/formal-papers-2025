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

public import Papers.arxiv_2512_01845.Security
public import Papers.arxiv_2512_01845.JpegIntegration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
# Concrete Non-Vacuity Witnesses

Provides unconditional, non-degenerate concrete witnesses on intended-domain objects for every
major definition and theorem family formalized from Perazzo et al., *"JPEGs Just Got Snipped:
Croppable Signatures Against Deepfake Images"* (`arXiv:2512.01845`):

1. **`modSevenPairingGroupFamily`**: a genuine symmetric prime-order `PairingGroupFamily` on
   `G₁ = G₂ = G_T = ZMod 7` with generator `1`, pairing `e(a, b) = a * b`, and polynomial-time
   encoded group/pairing operations.
2. **`witnessBaseScheme`**: a correct non-degenerate `Signature.Scheme` on `List Bool`.
3. **`nonvacuity_correctness_and_size_witness`**: jointly witnesses fixed-oracle correctness,
   multiplicative-`G_T` verification, sequential cropping, ROM completeness
   (`romVerify_romSign_crop`), and strict block-signature count advantage over Johnson et al. on a
   `3 × 4` image with `12` distinct blocks, proper `2 × 2` interior crop, and ephemeral key
   `k = 3 ∈ (ℤ_7)ˣ`.
4. **`nonvacuity_jpeg_integration_witness`**: jointly witnesses differential DC round-trip,
   differential-DC crop invariance failure with a nonzero preceding column, `g² = 4` full-signature
   size reduction on a `4 × 6` image (`g = 2`), and strict cropping-precision loss.
5. **`nonvacuity_security_witness`**: jointly witnesses a nontrivial `CallBounded 1 13 4`
   `CroppableForger` and both concrete EUF-CMA security bounds (Co-CDH and symmetric-pairing CDH).
-/

public section

namespace Papers.arxiv_2512_01845

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete prime-order symmetric pairing group family on `ZMod 7` -/

/-- Decode a binary encoding of a `ZMod 7` element into `Fin 7`. -/
@[expose] def decodeFin7 (bs : List Bool) : Fin 7 :=
  if bs == encNat 1 then ⟨1, by decide⟩
  else if bs == encNat 2 then ⟨2, by decide⟩
  else if bs == encNat 3 then ⟨3, by decide⟩
  else if bs == encNat 4 then ⟨4, by decide⟩
  else if bs == encNat 5 then ⟨5, by decide⟩
  else if bs == encNat 6 then ⟨6, by decide⟩
  else ⟨0, by decide⟩

/-- Reduce a natural number modulo `7` into `Fin 7`. -/
@[expose] def natModFin7 (a : ℕ) : Fin 7 :=
  let m := a % 7
  if m == 1 then ⟨1, by decide⟩
  else if m == 2 then ⟨2, by decide⟩
  else if m == 3 then ⟨3, by decide⟩
  else if m == 4 then ⟨4, by decide⟩
  else if m == 5 then ⟨5, by decide⟩
  else if m == 6 then ⟨6, by decide⟩
  else ⟨0, by decide⟩

private theorem decodeFin7_encNat (x : ZMod 7) :
    decodeFin7 (encNat x.val) = ⟨x.val, x.val_lt⟩ := by
  fin_cases x <;> decide

private theorem natModFin7_val (a : ℕ) : (natModFin7 a).1 = a % 7 := by
  have hlt : a % 7 < 7 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 7 <;> simp [natModFin7, h]

private theorem computableInPolyTime_decodeFin7 :
    ComputableInPolyTime decodeFin7 encBits (encFinite (Fin 7)) := by
  have hid : ComputableInPolyTime (fun bs : List Bool => bs) encBits encBits :=
    ComputableInPolyTime.id'
  have hbranch (k : ℕ) :
      ComputableInPolyTime (fun bs : List Bool => bs == encNat k) encBits encBool :=
    ComputableInPolyTime.beq hid (ComputableInPolyTime.const (encNat k))
  unfold decodeFin7
  refine ComputableInPolyTime.ite' (hbranch 1) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 2) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 3) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 4) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 5) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 6) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

private theorem computableInPolyTime_natModFin7 :
    ComputableInPolyTime natModFin7 encNat (encFinite (Fin 7)) := by
  have hmod : ComputableInPolyTime (fun a : ℕ => a % 7) encNat encNat :=
    ComputableInPolyTime.binary_mod' ComputableInPolyTime.id' (ComputableInPolyTime.const 7)
  have hbranch (k : ℕ) :
      ComputableInPolyTime (fun a : ℕ => (a % 7) == k) encNat encBool :=
    ComputableInPolyTime.beq hmod (ComputableInPolyTime.const k)
  unfold natModFin7
  refine ComputableInPolyTime.ite' (hbranch 1) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 2) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 3) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 4) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 5) (ComputableInPolyTime.const _) ?_
  refine ComputableInPolyTime.ite' (hbranch 6) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

/-- Encoded addition on `ZMod 7`. -/
@[expose] def addMod7 (p : Unit × List Bool × List Bool) : List Bool :=
  (fun q : Fin 7 × Fin 7 => encNat ((q.1.1 + q.2.1) % 7)) (decodeFin7 p.2.1, decodeFin7 p.2.2)

/-- Encoded scalar multiplication on `ZMod 7`. -/
@[expose] def smulMod7 (p : Unit × ℕ × List Bool) : List Bool :=
  (fun q : Fin 7 × Fin 7 => encNat ((q.1.1 * q.2.1) % 7)) (natModFin7 p.2.1, decodeFin7 p.2.2)

/-- Encoded bilinear pairing `(a, b) ↦ a * b` on `ZMod 7`. -/
@[expose] def mulMod7 (p : Unit × List Bool × List Bool) : List Bool :=
  (fun q : Fin 7 × Fin 7 => encNat ((q.1.1 * q.2.1) % 7)) (decodeFin7 p.2.1, decodeFin7 p.2.2)

private theorem computableInPolyTime_addMod7 :
    ComputableInPolyTime addMod7 (encDescBitsPair encUnit) encBits := by
  have hinner : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool => (decodeFin7 p.2.1, decodeFin7 p.2.2))
      (encDescBitsPair encUnit) (encPair (encFinite (Fin 7)) (encFinite (Fin 7))) := by
    have hsnd := ComputableInPolyTime.snd encUnit (encPair encBits encBits)
    have hx := ComputableInPolyTime.comp' computableInPolyTime_decodeFin7
      (ComputableInPolyTime.fst' hsnd)
    have hy := ComputableInPolyTime.comp' computableInPolyTime_decodeFin7
      (ComputableInPolyTime.snd' hsnd)
    exact ComputableInPolyTime.prod hx hy
  exact ComputableInPolyTime.trans
    (f := fun p : Unit × List Bool × List Bool => (decodeFin7 p.2.1, decodeFin7 p.2.2))
    (g := fun q : Fin 7 × Fin 7 => encNat ((q.1.1 + q.2.1) % 7))
    hinner (ComputableInPolyTime.of_finite _)

private theorem computableInPolyTime_smulMod7 :
    ComputableInPolyTime smulMod7 (encPair encUnit (encPair encNat encBits)) encBits := by
  have hinner : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => (natModFin7 p.2.1, decodeFin7 p.2.2))
      (encPair encUnit (encPair encNat encBits))
      (encPair (encFinite (Fin 7)) (encFinite (Fin 7))) := by
    have hsnd := ComputableInPolyTime.snd encUnit (encPair encNat encBits)
    have ha := ComputableInPolyTime.comp' computableInPolyTime_natModFin7
      (ComputableInPolyTime.fst' hsnd)
    have hx := ComputableInPolyTime.comp' computableInPolyTime_decodeFin7
      (ComputableInPolyTime.snd' hsnd)
    exact ComputableInPolyTime.prod ha hx
  exact ComputableInPolyTime.trans
    (f := fun p : Unit × ℕ × List Bool => (natModFin7 p.2.1, decodeFin7 p.2.2))
    (g := fun q : Fin 7 × Fin 7 => encNat ((q.1.1 * q.2.1) % 7))
    hinner (ComputableInPolyTime.of_finite _)

private theorem computableInPolyTime_mulMod7 :
    ComputableInPolyTime mulMod7 (encDescBitsPair encUnit) encBits := by
  have hinner : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool => (decodeFin7 p.2.1, decodeFin7 p.2.2))
      (encDescBitsPair encUnit) (encPair (encFinite (Fin 7)) (encFinite (Fin 7))) := by
    have hsnd := ComputableInPolyTime.snd encUnit (encPair encBits encBits)
    have hx := ComputableInPolyTime.comp' computableInPolyTime_decodeFin7
      (ComputableInPolyTime.fst' hsnd)
    have hy := ComputableInPolyTime.comp' computableInPolyTime_decodeFin7
      (ComputableInPolyTime.snd' hsnd)
    exact ComputableInPolyTime.prod hx hy
  exact ComputableInPolyTime.trans
    (f := fun p : Unit × List Bool × List Bool => (decodeFin7 p.2.1, decodeFin7 p.2.2))
    (g := fun q : Fin 7 × Fin 7 => encNat ((q.1.1 * q.2.1) % 7))
    hinner (ComputableInPolyTime.of_finite _)

/-- Concrete prime-order group family on `ZMod 7` with generator `1`. -/
@[expose] noncomputable def modSevenGroupFamily : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := 7
  prime_order _ := by decide
  Carrier _ := ZMod 7
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := (1 : ZMod 7)
  card_carrier _ := by simp
  generator_ne_zero _ := by decide
  encode _ x := encNat x.val
  encode_injective _ x y h := ZMod.val_injective 7 (encNat.injective h)
  add := addMod7
  add_encode _ x y := by
    refine congrArg encNat ?_
    change ((decodeFin7 (encNat x.val)).1 + (decodeFin7 (encNat y.val)).1) % 7 = (x + y).val
    rw [decodeFin7_encNat x, decodeFin7_encNat y, ZMod.val_add]
  smul := smulMod7
  smul_encode _ a x := by
    refine congrArg encNat ?_
    change ((natModFin7 a).1 * (decodeFin7 (encNat x.val)).1) % 7 = ((a : ZMod 7) • x).val
    rw [natModFin7_val a, decodeFin7_encNat x, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 7
  computableInPolyTime_generator := ComputableInPolyTime.const (encNat (1 : ZMod 7).val)
  computableInPolyTime_add := by exact computableInPolyTime_addMod7
  computableInPolyTime_smul := by exact computableInPolyTime_smulMod7

private theorem mulMod7_encode (u v : ZMod 7) :
    mulMod7 ((), encNat u.val, encNat v.val) = encNat (u * v).val := by
  refine congrArg encNat ?_
  change ((decodeFin7 (encNat u.val)).1 * (decodeFin7 (encNat v.val)).1) % 7 = (u * v).val
  rw [decodeFin7_encNat u, decodeFin7_encNat v, ZMod.val_mul]

/-- Concrete symmetric prime-order `PairingGroupFamily` on `G₁ = G₂ = G_T = ZMod 7` with
non-degenerate bilinear pairing `e(a, b) = a * b`. -/
@[expose] noncomputable def modSevenPairingGroupFamily : PairingGroupFamily where
  G₀ := modSevenGroupFamily
  G₁ := modSevenGroupFamily.self
  GT := modSevenGroupFamily.self
  pair _ := LinearMap.mul (ZMod 7) (ZMod 7)
  pair_generator _ := by
    change (1 : ZMod 7) * (1 : ZMod 7) = (1 : ZMod 7)
    decide
  pairEncoded := mulMod7
  pairEncoded_encode _ u v := by exact mulMod7_encode u v
  computableInPolyTime_pairEncoded := by exact computableInPolyTime_mulMod7

/-- Concrete group-parameter descriptor for `modSevenPairingGroupFamily`. -/
@[expose] def modSevenDesc : modSevenPairingGroupFamily.G₀.Desc := ()

/-- Concrete `Fintype` instance for `modSevenPairingGroupFamily.G₀.Carrier modSevenDesc` (`ZMod 7`).
-/
instance : Fintype (modSevenPairingGroupFamily.G₀.Carrier modSevenDesc) :=
  (inferInstance : Fintype (ZMod 7))

/-! ### Concrete non-degenerate base signature scheme, image, crops, and forger -/

/-- Concrete deterministic base signature scheme over `List Bool` used to witness correctness and
security theorems (satisfies `Scheme.Correct` and rejects wrong signatures). -/
noncomputable def witnessBaseScheme :
    Cslib.Crypto.Signature.Scheme Unit Unit (List Bool) (List Bool) where
  keyGen := pure ((), ())
  sign _ m := pure m
  verify _ m σ := σ == m

/-- `witnessBaseScheme` satisfies `Scheme.Correct`. -/
theorem witnessBaseScheme_correct : witnessBaseScheme.Correct := by
  intro keys _ m σ hσ
  simp only [witnessBaseScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  simp [witnessBaseScheme]

private theorem witnessBaseScheme_keyGen_mem :
    ((), ()) ∈ (ProbComp.eval witnessBaseScheme.keyGen).support := by
  simp [witnessBaseScheme]

private theorem witnessBaseScheme_verify_self (m : List Bool) :
    witnessBaseScheme.verify () m m = true := by
  simp [witnessBaseScheme]

/-- Concrete `3 × 4` image with 12 pairwise-distinct nontrivial block payloads. -/
@[expose] def witnessImage : ImageGrid (List Bool) where
  height := 3
  width := 4
  blocks := Matrix.of fun i j => encNat (4 * i.1 + j.1 + 1)

/-- Proper interior `2 × 2` cropping rectangle `[2, 3] × [2, 3]` inside the `3 × 4` image. -/
@[expose] def witnessRect : CropRect 3 4 where
  i₁ := 2
  i₂ := 3
  j₁ := 2
  j₂ := 3
  hi₁ := by omega
  hi₁₂ := by omega
  hi₂ := by omega
  hj₁ := by omega
  hj₁₂ := by omega
  hj₂ := by omega

/-- Nested `1 × 2` cropping rectangle `[1, 1] × [1, 2]` inside `witnessRect`. -/
@[expose] def witnessSubRect : CropRect witnessRect.croppedHeight witnessRect.croppedWidth where
  i₁ := 1
  i₂ := 1
  j₁ := 1
  j₂ := 2
  hi₁ := by decide
  hi₁₂ := by decide
  hi₂ := by decide
  hj₁ := by decide
  hj₁₂ := by decide
  hj₂ := by decide

/-- Nontrivial ephemeral unit `k = 3 ∈ (ℤ_7)ˣ` (with inverse `5 ∈ (ℤ_7)ˣ`, `k ≠ 1`, `k ≠ 0`). -/
@[expose] def witnessEphemeralKey :
    (ZMod (modSevenPairingGroupFamily.G₀.order modSevenDesc))ˣ where
  val := (3 : ZMod 7)
  inv := (5 : ZMod 7)
  val_inv := by decide
  inv_val := by decide

/-- Concrete non-constant hash oracle `List Bool → ZMod 7` returning nonzero elements. -/
def witnessOracle (m : List Bool) : modSevenPairingGroupFamily.G₀.Carrier modSevenDesc :=
  ((m.length % 6 + 1 : ℕ) : ZMod 7)

/-- Concrete `2 × 2` cropped matrix agreeing with `cropMatrix witnessImage.blocks witnessRect`
everywhere except at `(0, 0)` where the block payload is tampered. -/
def witnessTamperedCropped :
    Matrix (Fin witnessRect.croppedHeight) (Fin witnessRect.croppedWidth) (List Bool) :=
  Matrix.of fun a b =>
    if (a, b) = (⟨0, by decide⟩, ⟨0, by decide⟩) then [true, false, true, true]
    else cropMatrix witnessImage.blocks witnessRect a b

/-- Concrete nontrivial adaptive `CroppableForger`: queries `sign` on `witnessImage`, queries the
random oracle once on a fresh tampered block message, and outputs a tampered `2 × 2` candidate. -/
noncomputable def witnessForger :
    CroppableForger modSevenPairingGroupFamily modSevenDesc Unit (List Bool) where
  Coins := Unit
  coins := pure ()
  forge _ _ := do
    let fullSig ← OracleComp.query
      (spec := CroppableSpec modSevenPairingGroupFamily modSevenDesc (List Bool))
      (.inl witnessImage)
    let _ ← OracleComp.query
      (spec := CroppableSpec modSevenPairingGroupFamily modSevenDesc (List Bool))
      (.inr [true, false, true, true])
    let croppedSig := cropFullSignature modSevenPairingGroupFamily modSevenDesc fullSig witnessRect
    return {
      height := 3
      width := 4
      rect := witnessRect
      cropped := witnessTamperedCropped
      sig := croppedSig
    }

/-- `witnessForger` satisfies `CallBounded 1 13 4` (`1` signing query on a `12`-block image,
`1` direct RO query, and `4`-block cropped candidate). -/
theorem witnessForger_callBounded : witnessForger.CallBounded 1 13 4 := by
  have hsign : ∀ PK c, (witnessForger.forge PK c).IsCostBounded imageSignCost 1 := by
    intro PK c
    refine (OracleComp.IsCostBounded.bind
      (OracleComp.IsCostBounded.query (cost := imageSignCost) (Sum.inl witnessImage)) fun _ =>
      OracleComp.IsCostBounded.bind
        (OracleComp.IsCostBounded.query (cost := imageSignCost)
          (Sum.inr [true, false, true, true]))
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
    simp [imageSignCost_inl, imageSignCost_inr]
  have hro : ∀ PK c, (witnessForger.forge PK c).IsCostBounded
      (fun q : ImageGrid (List Bool) ⊕ List Bool => match q with | .inl _ => 0 | .inr _ => 1)
      1 := by
    intro PK c
    refine (OracleComp.IsCostBounded.bind
      (OracleComp.IsCostBounded.query (Sum.inl witnessImage)) fun _ =>
      OracleComp.IsCostBounded.bind
        (OracleComp.IsCostBounded.query (Sum.inr [true, false, true, true])) fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono ?_
    simp
  have himg : ∀ PK c, (witnessForger.forge PK c).QueriesSatisfy
      (fun q : ImageGrid (List Bool) ⊕ List Bool =>
        match q with | .inl img => img.height * img.width ≤ 12 | .inr _ => True) := by
    intro PK c
    refine OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query (by simp [witnessImage])) fun _ =>
      OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ =>
        OracleComp.QueriesSatisfy.pure _
  have hout : ∀ PK c, OutputsSatisfy (fun cand => cand.rect.blockCount ≤ 4)
      (witnessForger.forge PK c) := by
    intro PK c
    refine OutputsSatisfy.query_bind fun _ => OutputsSatisfy.query_bind fun _ =>
      OutputsSatisfy.pure ?_
    change witnessRect.blockCount ≤ 4
    decide
  exact CroppableForger.CallBounded.of_separate hsign hro himg hout

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witness theorems -/

/-- **Unconditional non-vacuity witness for correctness, sequential cropping, and size advantage**:
jointly instantiates `verifyWithOracle_cropFullSignature`, `verifyWithOracleMul_cropFullSignature`,
`verifyWithOracle_sequential_crop`, `romVerify_romSign_crop`, and
`croppedSig_strictly_fewer_blockSigs_than_johnson` on the concrete `3 × 4` image, proper `2 × 2`
crop, nested `1 × 2` subcrop, ephemeral key `k = 3 ∈ (ℤ_7)ˣ`, and `modSevenPairingGroupFamily`. -/
theorem nonvacuity_correctness_and_size_witness :
    let hdr := encodeHeaderMsg 4 3
      (modSevenPairingGroupFamily.G₁.encode modSevenDesc
        ((witnessEphemeralKey : ZMod (modSevenPairingGroupFamily.G₀.order modSevenDesc)) •
          modSevenPairingGroupFamily.G₁.generator modSevenDesc))
    let fullSig := signWithOracle modSevenPairingGroupFamily modSevenDesc witnessOracle
      witnessEphemeralKey hdr witnessImage.blocks
    let croppedSig := cropFullSignature modSevenPairingGroupFamily modSevenDesc fullSig witnessRect
    let subCroppedSig := cropFullSignature modSevenPairingGroupFamily modSevenDesc fullSig
      (witnessRect.compose witnessSubRect)
    let jSig : JohnsonCroppedSignature (List Bool) 3 4 witnessRect :=
      johnsonCrop hdr (Matrix.of fun _ _ => hdr) witnessRect
    witnessEphemeralKey.val ≠ 0 ∧
    witnessEphemeralKey.val ≠ 1 ∧
    verifyWithOracle modSevenPairingGroupFamily modSevenDesc witnessBaseScheme.verify witnessOracle
      () witnessRect (cropMatrix witnessImage.blocks witnessRect) croppedSig = true ∧
    verifyWithOracleMul modSevenPairingGroupFamily modSevenDesc witnessBaseScheme.verify
      witnessOracle () witnessRect (cropMatrix witnessImage.blocks witnessRect) croppedSig = true ∧
    verifyWithOracle modSevenPairingGroupFamily modSevenDesc witnessBaseScheme.verify witnessOracle
      () (witnessRect.compose witnessSubRect)
      (cropMatrix witnessImage.blocks (witnessRect.compose witnessSubRect))
      subCroppedSig = true ∧
    croppedSigBlockCount modSevenPairingGroupFamily modSevenDesc croppedSig <
      johnsonCroppedBlockCount jSig ∧
    (∀ (out : Bool × List (List Bool × modSevenPairingGroupFamily.G₀.Carrier modSevenDesc)),
      out ∈ (((romSign modSevenPairingGroupFamily modSevenDesc witnessBaseScheme ()
          witnessImage).run []).bind fun res =>
        (OracleComp.interpret
          (ROMSignature.oracle (modSevenPairingGroupFamily.G₀.Carrier modSevenDesc))
          (romVerify modSevenPairingGroupFamily modSevenDesc witnessBaseScheme.verify ()
            witnessRect (cropMatrix witnessImage.blocks witnessRect)
            (cropFullSignature modSevenPairingGroupFamily modSevenDesc res.1 witnessRect))).run
          res.2).support →
      out.1 = true) := by
  dsimp only
  have hbase := witnessBaseScheme_verify_self (encodeHeaderMsg 4 3
    (modSevenPairingGroupFamily.G₁.encode modSevenDesc
      ((witnessEphemeralKey : ZMod (modSevenPairingGroupFamily.G₀.order modSevenDesc)) •
        modSevenPairingGroupFamily.G₁.generator modSevenDesc)))
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · exact verifyWithOracle_cropFullSignature modSevenPairingGroupFamily modSevenDesc
      witnessBaseScheme.verify witnessOracle () witnessEphemeralKey _ witnessImage.blocks
      witnessRect hbase
  · exact verifyWithOracleMul_cropFullSignature modSevenPairingGroupFamily modSevenDesc
      witnessBaseScheme.verify witnessOracle () witnessEphemeralKey _ witnessImage.blocks
      witnessRect hbase
  · exact verifyWithOracle_sequential_crop modSevenPairingGroupFamily modSevenDesc
      witnessBaseScheme.verify witnessOracle () witnessEphemeralKey _ witnessImage.blocks
      witnessRect witnessSubRect hbase
  · exact croppedSig_strictly_fewer_blockSigs_than_johnson modSevenPairingGroupFamily modSevenDesc
      _ _ (by decide)
  · intro out hout
    rw [PMF.mem_support_bind_iff] at hout
    obtain ⟨res, hres, hver⟩ := hout
    exact romVerify_romSign_crop modSevenPairingGroupFamily modSevenDesc (base := witnessBaseScheme)
      witnessBaseScheme_correct (keys := ((), ())) witnessBaseScheme_keyGen_mem
      witnessImage [] hres witnessRect hver

/-- **Unconditional non-vacuity witness for Section 4 JPEG integration**: jointly instantiates
`diffDecode_diffEncode`, `diffEncode_crop_ne_of_preceding_ne_zero` (on a concrete `3 × 4` DC
matrix with nonzero preceding column), `coarsenImage_blockCount_strict_lt` (`g = 2` on a `4 × 6`
image), and `exists_unaligned_cropRect`. -/
theorem nonvacuity_jpeg_integration_witness :
    let dc : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of fun i j => (i.1 : ℤ) + 2 * (j.1 : ℤ) + 1
    diffDecode (diffEncode dc) = dc ∧
    diffEncode (cropMatrix dc witnessRect) ≠ cropMatrix (diffEncode dc) witnessRect ∧
    2 * 3 < (2 * 2) * (2 * 3) ∧
    ∃ r : CropRect (2 * 2) (2 * 3), ¬ r.IsGranularityAligned 2 := by
  dsimp only
  let dc : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of fun i j => (i.1 : ℤ) + 2 * (j.1 : ℤ) + 1
  refine ⟨diffDecode_diffEncode dc, ?_, ?_, ?_⟩
  · exact diffEncode_crop_ne_of_preceding_ne_zero dc witnessRect (by decide) ⟨0, by decide⟩
      (by decide)
  · exact coarsenImage_blockCount_strict_lt (g := 2) (h := 2) (w := 3) (by decide)
      (by decide) (by decide)
  · exact exists_unaligned_cropRect (g := 2) (h := 2) (w := 3) (by decide) (by decide) (by decide)

/-- **Unconditional non-vacuity witness for the EUF-CMA security theorems**: jointly instantiates
the symmetric pairing `modSevenPairingGroupFamily`, `witnessBaseScheme`, `witnessForger` with
`CallBounded 1 13 4`, `succProbability_croppableEufCmaGame_le`, and
`succProbability_croppableEufCmaGame_le_cdh`. -/
theorem nonvacuity_security_witness :
    modSevenPairingGroupFamily.G₁ = modSevenPairingGroupFamily.G₀.self ∧
    witnessForger.CallBounded 1 13 4 ∧
    Game.succProbability (croppableEufCmaGame modSevenPairingGroupFamily modSevenDesc
      witnessBaseScheme witnessForger) ≤
      (witnessBaseScheme.eufCmaExperiment
        (baseSignatureForger modSevenPairingGroupFamily modSevenDesc
          witnessForger)).succProbability +
      ((1 : ℕ).choose 2 : ℝ≥0) /
        ((modSevenPairingGroupFamily.G₀.order modSevenDesc - 1 : ℕ) : ℝ≥0) +
      ((modSevenPairingGroupFamily.G₀.order modSevenDesc : ℝ≥0) /
        ((modSevenPairingGroupFamily.G₀.order modSevenDesc - 1 : ℕ) : ℝ≥0)) *
        (1 : ℝ≥0) * ((13 + 4 : ℕ) : ℝ≥0) *
        cdhAdvantage (modSevenPairingGroupFamily.G₀.order modSevenDesc)
          (modSevenPairingGroupFamily.G₀.generator modSevenDesc)
          (cdhReduction modSevenPairingGroupFamily modSevenDesc rfl witnessBaseScheme
            witnessForger 1 (13 + 4)) := by
  refine ⟨rfl, witnessForger_callBounded, ?_⟩
  simpa only [Nat.cast_one] using
    succProbability_croppableEufCmaGame_le_cdh modSevenPairingGroupFamily modSevenDesc rfl
      witnessBaseScheme witnessForger witnessForger_callBounded

end Papers.arxiv_2512_01845
